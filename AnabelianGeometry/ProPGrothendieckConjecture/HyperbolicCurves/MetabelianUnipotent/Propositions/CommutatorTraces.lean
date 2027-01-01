import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] (A : Cu X Q) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h) (S : Set X.Ω)
def Cu.Tq (ψ ψ' : Q → ℂ_[p]) : Prop := ∀ N, N = Subgroup.closure {κ ∈ A.GaloisInducedAutomorphisms S | IsTrivialOnHoms p ⊤ κ} → ∀ κ ∈ ⁅N, N⁆, (my ⊤ x i e κ ψ).trace * (ψ' (x i) - 1) ^ 2 = (my ⊤ x i e κ ψ').trace * (ψ (x i) - 1) ^ 2
def Cu.TracesAgreeAlongWeightOneLines (ζ ξ : Q → ℂ_[p]) : Prop := ∀ l (z : ℂ_[p]), IsBoundedHom ⊤ l → A.HasWeight₂ ⊤ 1 l → ‖z‖ < (p : ℝ)⁻¹ → A.Tq x i e S (ζ * fun a => exp (z * l a)) (ξ * fun a => exp (z * l a))
end
def T9 : Prop := A1' fun p _ X _ A h x => CurveLayerCondition A ⊤ → ∀ r i (e : Fin r → Ix h) (S : Set X.Ω) (ζ ξ : CharacterSpace₂ p ⊤), EnumeratesComplementOfPair₂ i e → 3 ≤ r → S.Finite → Tr ζ → Tr ξ → HasBigImageAt ⊤ x i e (A.GaloisInducedAutomorphisms S) ζ → HasBigImageAt ⊤ x i e (A.GaloisInducedAutomorphisms S) ξ → A.TracesAgreeAlongWeightOneLines x i e S ζ.1 ξ.1 →
  ∃ f : A.P → ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ζ.1 c → ∃ c', NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ξ.1 c' ∧ ∀ᶠ V in A.𝓩, A.bz ζ.1 c V = f V * A.bz ξ.1 c' V
end ProPGrothendieck.HyperbolicCurves
