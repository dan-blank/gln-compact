import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import ForMathlib.Compatibility.Statements
import Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

instance : IsProbabilityMeasure (dz n) := by unfold dz; infer_instance
instance : Measure.IsAddHaarMeasure (dz n) := by unfold dz; infer_instance
instance : (dz n).IsOpenPosMeasure := inferInstance

attribute [simp] evalTorus_monomial

theorem continuous_mFourier_weight (w : W n) : Continuous fun t : T n => mFourier w t := (mFourier w).continuous

theorem memLp_of_continuous {g : T n → ℂ} (hg : Continuous g) (p) : MemLp g p (dz n) :=
  MemLp.of_bound hg.aestronglyMeasurable ‖(⟨g, hg⟩ : C(T n, ℂ))‖
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨g, hg⟩ : C(T n, ℂ)) x)

theorem memLp_ev (f : IntLaurentPolynomialRing n) (p) : MemLp (fun t => ev t f) p (dz n) :=
  memLp_of_continuous (continuous_ev f) p

end SchurFunctorLifts
end
end
