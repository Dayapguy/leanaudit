import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
from types import SimpleNamespace
import leanaudit as la


class ReplayCacheTest(unittest.TestCase):
    def test_shared_imports_and_invalidation(self):
        with tempfile.TemporaryDirectory() as temp:
            project = Path(temp)
            build = project / ".lake/build/lib/lean"
            build.mkdir(parents=True)
            for name in ("Root", "Left", "Right"):
                (project / (name + ".lean")).write_text("" if name == "Root" else "import Root")
                (build / (name + ".olean")).write_bytes(name.encode() * 100000)

            modules = ["Left", "Right"]
            read = Path.read_text
            with patch.object(la, "cache_root", return_value=project), \
                 patch.object(la, "export_tools", return_value=None), \
                 patch.object(la, "lake", return_value="lake"), \
                 patch.object(la, "run", return_value=SimpleNamespace(returncode=0)) as run, \
                 patch.object(Path, "read_text", autospec=True, side_effect=read) as reads:
                def replay():
                    result = la.kernel_replay(project, modules, 10, cache=True)
                    self.assertEqual(result, dict.fromkeys(modules, "ok"))

                replay()
                self.assertEqual(reads.call_count, 3)
                for name in modules:
                    key = hashlib.sha256(name.encode() + b"|")
                    for dep in sorted([name, "Root"]):
                        digest = hashlib.sha256((build / (dep + ".olean")).read_bytes()).hexdigest()
                        key.update(f"|{dep}={digest}".encode())
                    self.assertTrue((project / "replay" / key.hexdigest()).exists())
                replay()
                self.assertEqual(run.call_count, 2)
                (build / "Root.olean").write_bytes(b"edited")
                replay()
                self.assertEqual(run.call_count, 4)
                (project / "Right.lean").unlink()
                replay()
                self.assertEqual(run.call_count, 5)
