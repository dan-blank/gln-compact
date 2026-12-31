import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.PushforwardGrowth
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.ChartLinearAlgebra.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def InvarianceStep : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (φ : MulAut F) (χ : ℤ_[p])
    (Q : Dist p F) (W : Subgroup F) (hW : IsOpen (W : Set F)) (h' : ℕ) (J : F → Lat p (Fin h'))
    (hJ : ContinuousOn J W) (i : ℕ) (ΦY : Module.End ℤ_[p] (Lat p (Fin h'))) (b : ℤ_[p]),
    (∀ x ∈ W, ∀ y ∈ W, J (x * y) = J x + J y) → Keeps (φ ^ p ^ i : MulAut F) W →
    (∀ x ∈ W, J ((φ ^ p ^ i : MulAut F) x) = ΦY (J x)) → IsCharacterEquivariant p φ χ Q W →
    b * χ ^ p ^ i = 1 → Inv p (latticePushforward p Q W hW J hJ) (b • ΦY)

def LinearFormEstimates : Prop :=
  ∀ (h : ℕ) (L : Module.End ℤ_[p] (Lat p (Fin h))) (z : Lat p (Fin h)),
    Prim p z → ¬ Eig p (One p 2 L) z →
    ∃ n₀ C₁ : ℕ, ∀ k ≥ n₀, ∀ v ∈ cell p n₀ z, ∀ (h' : ℕ)
      (P : Lat p (Fin h') →ₗ[ℤ_[p]] Lat p (Fin h)) (ΦY : Module.End ℤ_[p] (Lat p (Fin h')))
      (b : ℤ_[p]),
      (∀ y, P (ΦY y) = (One p 2 L ^ p ^ k) (P y)) →
      (∀ y, ∃ (u : ℤ_[p]) (w : Lat p (Fin h)), P y = u • v + (p : ℤ_[p]) ^ k • w) →
      (∀ (u : ℤ_[p]) (w : Lat p (Fin h)), ∃ y, P y = u • v + (p : ℤ_[p]) ^ k • w) →
      ‖b - 1‖ ≤ (p : ℝ) ^ (-((k : ℤ) + 2)) →
      ∃ (s s'' : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p]) (C₀ : ℕ), C₀ ≤ C₁ ∧ 2 ≤ C₀ ∧ C₀ < k ∧
        (∃ e₁ e₂, s e₁ = 1 ∧ s'' e₁ = 0 ∧ s e₂ = 0 ∧ s'' e₂ = 1) ∧
        (∀ x ∈ FormCongruentOneSet p s k, ∀ t : ℕ,
          ‖s (((b • ΦY) ^ t) x) - s x‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 1)) ∧
          ‖s'' (((b • ΦY) ^ t) x) - s'' x‖ = ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(C₀ : ℤ))) ∧
        (∀ x, x ∈ FormCongruentOneSet p s k ↔ P x ∈ cell p k v) ∧
        ∀ x ∈ FormCongruentOneSet p s k, Prim p (P x) ∧ ¬ ∃ j : ℕ, Eig p (One p 2 L ^ p ^ j) (P x)

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
