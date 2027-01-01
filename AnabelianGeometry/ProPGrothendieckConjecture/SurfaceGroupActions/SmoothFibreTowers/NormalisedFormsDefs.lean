import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
def NormalisedFormsLimit : Prop := ForAllBaseCharts fun p _ _ Y Z W _ _ _ h r x _ c => ∀ X t₀ (S : W.X.ValuationRings → NodalCurveWithGroup p Y.Q Y.g) (F : W.X.ValuationRings → MvPolynomial (Ix h ⊕ Ix h) ℂ_[p]) (D : Set W.X.ValuationRings), D ⊆ c.Y0 →
  (∀ V ∈ D, Z.IsBoundedFibreOverLine (W.De V) X t₀ (S V) ∧ IsPulledBackChowForm (S V) r x (F V)) →
  A.Lim D (A.Rb (io p) D) fun _ _ ξ ξ' => ∀ e e', ξ (fun V => (F V).coeff e) * ξ' (fun V => (F V).coeff e') = ξ (fun V => (F V).coeff e') * ξ' (fun V => (F V).coeff e)
def NormalisedPullbacksExist : Prop := ∀ (p : ℕ) [Fact p.Prime] (h n : ℕ) (F : MvPolynomial (Fin h ⊕ Fin h) (Qb p)) (A : Matrix (Fin h) (Ix h) ℂ_[p]), NodalCurveReduction.IsSymmetricBihomogeneous n F → Function.Surjective A.mulVec →
  F.IsHomogeneous (2 * n) ∧ (∃ F', IsNormalisedPullback F A F') ∧ ∀ F', IsNormalisedPullback F A F' → F'.IsHomogeneous (2 * n) ∧ ∃ c ≠ 0, ∀ a b, NodalCurveReduction.e2 F' a b = c * NodalCurveReduction.e2 (map (algebraMap _ ℂ_[p]) F) (A *ᵥ a) (A *ᵥ b)
end ProPGrothendieck.SurfaceActionLimitTower.J
