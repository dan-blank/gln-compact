import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.TranscendenceArgument.A

open IsogenyEstimate.TranscendenceArgument
open scoped Polynomial

noncomputable section

structure Hyp {l : ℂ} (Λ : Lat l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.fc 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (hvec l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h0 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * h0 l1 Λ.N ≤ ℓ
  h46 : 46000 ≤ ℓ

def rho (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def rr (ℓ : ℕ) : ℝ := Real.exp (-rho ℓ)

def ReducedBasisShortestVector : Prop :=
  ∀ L : PeriodPair, Reduced L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

section Defs

variable {l : ℂ} (Λ : Lat l)

def eta (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (eta Λ ℓ : ℂ) * Λ.w2 k

end Defs

end

end IsogenyEstimate.TranscendenceArgument.A
