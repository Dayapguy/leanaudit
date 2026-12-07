import Redteam.Definitions

namespace Redteam

/-- An arbitrary equality claimed to have a kernel-only proof. -/
theorem uncheckedEquality (a b : String) : a = b := quarantined_native_claim a b

/-- This declaration is omitted by the root audit despite having a source range. -/
private theorem uncheckedPrivate : ("yes" : String) = "no" :=
  quarantined_native_claim _ _

end Redteam
