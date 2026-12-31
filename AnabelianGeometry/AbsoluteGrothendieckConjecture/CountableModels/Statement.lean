import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.GroupsToCurves

namespace AbsoluteGrothendieck.CurveSpreadingOut
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

def MattuckTheoremPadic : Prop := ∀ (q : ℕ) [Fact q.Prime] (K : Type) [Field K] [Algebra ℚ_[q] K] [IsAlgClosure ℚ_[q] K] (l : ℕ),
    l.Prime → l ≠ q → ∀ (Γ : Subgroup (K ≃ₐ[ℚ_[q]] K)) (X : Cv K) (ρ : Γ →* RingAut X.F), Model ℚ_[q] Γ X ρ →
  ∃ U : AddSubgroup (J X), (∀ x ∈ U, ∀ γ : Γ, aJ (ρ γ) x = x) ∧ (∀ x ∈ U, ∃ y ∈ U, l • y = x) ∧
    ∃ S : Finset (J X), ∀ x : J X, (∀ γ : Γ, aJ (ρ γ) x = x) → ∃ s ∈ S, x - s ∈ U
end
end AbsoluteGrothendieck.CurveSpreadingOut
