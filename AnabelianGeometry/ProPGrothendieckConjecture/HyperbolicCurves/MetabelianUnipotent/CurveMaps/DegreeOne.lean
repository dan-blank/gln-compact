import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CommutatorTraces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.DualBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries IntermediateField AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem Zc_comp_continuous_mulHom {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {F : Type} [FunLike F P Q] [MulHomClass F P Q] (e : F) (c : Continuous e)
    {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ e) := continuousHom_comp_of_map_mul z c.continuousOn (fun a _ b _ => map_mul e a b) fun _ _ => trivial
variable {M M' : IntermediateField (Qb p) X.Ω}
theorem Po_continuous {k Q : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (l : MetabelianPolynomialFunctions k Q) : Continuous l.1 :=
  Algebra.adjoin_induction (fun _ h => h.1) (fun _ => continuous_const) (fun _ _ _ _ a b => a.add b) (fun _ _ _ _ a b => a.mul b) l.2
end ProPGrothendieck.HyperbolicCurves
