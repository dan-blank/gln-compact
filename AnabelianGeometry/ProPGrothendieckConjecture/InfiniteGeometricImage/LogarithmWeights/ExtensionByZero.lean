import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LogarithmAction

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime]
scoped instance tR : TopologicalSpace (PolynomialPowerSeries ℂ_[p]⟦X⟧) := .induced (fun f (a : ℕ × ℕ × ℕ) => cf a.1 a.2.1 a.2.2 f) inferInstance
theorem continuous_iff_continuous_cf {T : Type} [TopologicalSpace T] {c : T → PolynomialPowerSeries ℂ_[p]⟦X⟧} : Continuous c ↔ ∀ i n j, Continuous (cf i n j ∘ c) := continuous_induced_rng.trans (continuous_pi_iff.trans ⟨fun h i n j => h (i, n, j), fun h _ => h _ _ _⟩)
@[fun_prop] theorem continuous_cf₂ (i n j) : Continuous (cf (k := ℂ_[p]) i n j) := continuous_iff_continuous_cf.1 continuous_id i n j
scoped instance polynomialPowerSeries_t2Space : T2Space (PolynomialPowerSeries ℂ_[p]⟦X⟧) := IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h => polynomialPowerSeries_coeff_ext fun i n j => congrFun h (i, n, j)⟩
scoped instance polynomialPowerSeries_isTopologicalRing : IsTopologicalRing (PolynomialPowerSeries ℂ_[p]⟦X⟧) where
  continuous_add := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_add]; fun_prop
  continuous_mul := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_mul]; fun_prop
  continuous_neg := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_neg]; fun_prop
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {E c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {K G : Subgroup (MulAut Q)} {φ : Q → ℂ_[p]}
omit [TopologicalSpace Q] in
def xt (i n j : ℕ) : (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap _ Subtype.val ∘ₗ (kc i n j).compLeft U
omit [TopologicalSpace Q]
variable [TopologicalSpace Q]
variable [IsTopologicalGroup Q] (H : AdK p G)
include H
end ProPGrothendieck.SO.P
