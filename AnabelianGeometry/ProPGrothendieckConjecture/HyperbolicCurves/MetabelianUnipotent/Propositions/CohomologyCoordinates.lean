import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] (A₀ : Cu X P) (A : Cu X Q) (u : (Q → ℂ_[p]) → P → ℂ_[p]) (Γ : Subgroup X.Au)
  (l : Q → ℂ_[p]) {r : ℕ} (R : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧)
def IsCohomologyCoordinates : Prop := (∀ d, IsFormalCocycle l d → (R d = 0 ↔ ∃ a ≠ (0 : ℂ_[p]⟦X⟧), ∃ b : ℂ_[p]⟦X⟧, a • d = b • (ex ∘ l - 1))) ∧ ∃ b : Fin r → _, (∀ k, IsFormalCocycle l (b k)) ∧ (Matrix.of fun j k => R (b k) j).det ≠ 0
def Cu.IsStableHomTrivialSubgroup : Prop := HoldsNearIdentity₃ X fun s => (s ∈ Γ → ∀ κ, A.IsCompatibleAutomorphismPair s κ → IsTrivialOnHoms p ⊤ κ) ∧ ∀ γ, γ ∈ Γ ↔ s * γ * s⁻¹ ∈ Γ
def Cu.HomTrivialGaloisSubgroup : Subgroup X.Au := Subgroup.closure {s | ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ IsTrivialOnHoms p ⊤ κ}
def Cu.SubgroupScalarNearOne : Prop := HoldsNearIdentity₃ X fun s => s ∈ Γ → ∀ κ, A.IsCompatibleAutomorphismPair s κ → A.ActsByScalarsOnSubdisc κ
def Cu.IsAdmissibleRankSixCurveGroup : Prop := A.IsProPGroupOfCurve₂ ∧ weightOneFormProperties A ∧ A.HasRank₂ ⊤ 6
end
def F5 (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p) (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Cu X Q) (r : ℕ), (Fin (r + 1) → Q) → Prop) : Prop := AL' fun p _ X Q _ _ A O r x => O = ⊤ → A.IsProPGroupOfCurve₂ → T p X Q A r x
def ForAllCurveGroups {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p) (T : ∀ (P : Type) [Group P] [TopologicalSpace P], Cu X P → Prop) : Prop := ∀ (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P] (A₀ : Cu X P), A₀.IsProPGroupOfCurve₂ → T P A₀
def AdmissibleCurveCondition : Prop := AC' fun _ _ _ _ _ _ A => A.IsAdmissibleRankSixCurveGroup → CurveLayerCondition A ⊤
def CD5 : Prop := F5 fun p _ _ _ _ _ A _ _ => ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, (∀ l ζ, A.HasCommonWeightOneKernel l → Tr ζ → A.KillsWeightOneKernel ζ → IsGermAt l ζ φ 0 → ∀ ψ, A.KillsWeightOneKernel ψ → φ ψ = 0) ∧ ((∀ ζ, Tr ζ → A.KillsWeightOneKernel ζ → φ ζ = 0) → ∀ ψ, A.KillsWeightOneKernel ψ → φ ψ = 0) ∧ ∃ l, A.HasCommonWeightOneKernel l
def OpenSubdiscAutomorphismSubgroup : Prop := F5 fun p _ _ Q _ _ A _ x => A.IsAdmissibleRankSixCurveGroup → ∀ N : Subgroup (MulAut Q), (∃ ψ, A.KillsWeightOneKernel ψ ∧ ψ.1 (x 0) ≠ 1) → (∀ n ∈ N, IsTrivialOnHoms p ⊤ n) → A.AutomorphismSubgroupCondition₂ ⊤ N → (∀ n ∈ N, A.ActsByScalarsOnSubdisc n) ∨ A.HoldsGenericallyOnSubdisc (AutomorphismSetConditionAt ⊤ x N)
def NonscalarForPuncturedCurve : Prop := F5 fun _ _ X Q _ _ A _ _ => CurveLayerCondition A ⊤ → ∀ g n (a b : Fin g → Q) (y : Fin (n + 1) → Q), A.IsCuspMarking ⊤ a b y → 2 ≤ n → 3 ≤ g + n → ForAllCurveGroups X fun _ _ _ A₀ => ¬ A.SubgroupScalarNearOne (A₀.HomTrivialGaloisSubgroup ⊓ A.HomTrivialGaloisSubgroup)
end ProPGrothendieck.HyperbolicCurves
