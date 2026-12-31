import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.QuotientHomomorphisms
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Correspondences
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section X

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def Lc (T : ThetaVarietyData K Ω) (x : T.M) : Set (ZarhinThetaJacobians.ThetaQuotientGroup T) :=
  {y | ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ y = ZarhinThetaJacobians.cl T (T.red s x)}

def cv {l : ℕ} [Fact l.Prime] {T₀ T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l])
    (v : n → ℚ_[l]) : ZarhinThetaJacobians.ThetaQuotientGroup T :=
  ∑ i, ι i (ι₀ ((c i : ℚ_[l]) • v))

end X

end PadicSections.G.Mv
