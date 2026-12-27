"""Regression tests for source reuse during verdict generation."""
import os
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import leanaudit as audit


class SourceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.project = Path(tmp.name)
        self.file = self.project / "Main.lean"
        self.sources = audit.SourceCache()
        self.hits = [audit.SourceHit("notation", "review", "Defs.lean", 1, 'notation "custom"', "")]

    def verdict(self, line, end=None, hits=None):
        row = dict(module="Main", line=line, endLine=end or line, found=True, kind="theorem",
                   usesSorry=False, usesNativeDecide=False, nonstandardAxioms=[], isUnsafe=False)
        return audit.judge(row, {}, self.hits if hits is None else hits,
                           self.project, sources=self.sources)

    def test_one_read_and_parse_with_distinct_windows(self):
        text = ("/- outer /- nested -/\ncustom -/ theorem a : True := by custom\n"
                "lemma b : let x := custom; x = x := by rfl\n"
                '-- open scoped Hidden\nopen scoped Visible\n'
                'theorem c : True := by\n  trivial\n')
        self.file.write_text(text, encoding="utf-8")
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as read, \
                patch.object(audit, "strip_comments", wraps=audit.strip_comments) as strip:
            self.assertEqual(self.verdict(2).review, [])
            self.assertIn("project notation", self.verdict(3).review[0])
            review = self.verdict(6, 7).review
            self.assertEqual(len(review), 1)
            self.assertIn("open scoped", review[0])
            read.assert_called_once()
            self.assertEqual(sum(call.args == (text,) for call in strip.call_args_list), 1)

    def test_no_notation_still_checks_scope(self):
        self.file.write_text("open scoped A\ntheorem a : True := by trivial", encoding="utf-8")
        with patch.object(audit, "statement_source") as statement:
            self.assertIn("open scoped", self.verdict(2, hits=[]).review[0])
            statement.assert_not_called()

    def test_missing_edited_and_deleted(self):
        self.assertEqual(self.verdict(1).review, [])
        self.file.write_text("lemma a : custom := by trivial", encoding="utf-8")
        self.assertIn("project notation", self.verdict(1).review[0])
        stamp = self.file.stat().st_mtime_ns + 2_000_000_000
        self.file.write_text("lemma a : normal := by trivial", encoding="utf-8")
        os.utime(self.file, ns=(stamp, stamp))
        self.assertEqual(self.verdict(1).review, [])
        self.file.unlink()
        self.assertEqual(self.verdict(1).review, [])

    def test_new_pass_reads_again(self):
        self.file.write_text("lemma a : custom := by trivial", encoding="utf-8")
        self.verdict(1)
        self.sources = audit.SourceCache()
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as read:
            self.verdict(1)
            read.assert_called_once()
