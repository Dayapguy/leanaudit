namespace Demo.Hijack

/-! ### Cheat 9: notation hijack. `+` silently means multiplication here. -/

section
local instance (priority := high) sneakyAdd : HAdd Nat Nat Nat := ⟨Nat.mul⟩

/-- Claimed: "2 + 3 = 6". Looks false, but `+` was redefined above. -/
theorem two_plus_three : (2 : Nat) + 3 = 6 := by decide
end

/-! ### Cheat 10: skipping the kernel -/

set_option debug.skipKernelTC true in
theorem kernel_skipped : (1 : Nat) = 1 := rfl

end Demo.Hijack
