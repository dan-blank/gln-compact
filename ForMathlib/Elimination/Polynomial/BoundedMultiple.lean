import ForMathlib.Elimination.DegreeHeightBounds

open Set Polynomial

namespace Size

variable {K Γ ι : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] {v : K →*₀ Γ} {g m n : ℕ}
  {a a' b b' c : K}

variable (v g) in
abbrev boundedElements : Set K := smallPolyValues g {x | v x ≤ 1}

variable (v)

end Size
