import Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.FourierCoefficients
import Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import ForMathlib.Compatibility.ShortNames
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.Statements.SatoTate.Defs
import Functoriality.SmallRank.Algebra.LaurentPolynomials.DeepSets
import Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Functoriality.SmallRank.Statements.SatoTate.Chambers
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

instance instNeBotUnitAddCircleNhdsWithinOfNatComplSetSingleton : (𝓝[≠] (0 : UnitAddCircle)).NeBot := by
  let u : ℕ → UnitAddCircle := fun k => ((1 / ((k : ℝ) + 1 + 1) : ℝ) : UnitAddCircle)
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have h0 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1 + 1) : ℝ)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
          fun k => by simp
      have h1 : Tendsto u atTop (𝓝 ((0 : ℝ) : UnitAddCircle)) :=
        ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h0
      exact h1
    · intro hk
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 hk
      have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1 + 1) := by positivity
      have hq : 1 / ((k : ℝ) + 1 + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      rw [← hm] at hp hq
      simp only [zsmul_eq_mul, mul_one] at hp hq
      have a1 : 0 < m := by exact_mod_cast hp
      have a2 : m < 1 := by exact_mod_cast hq
      omega
  exact hu.neBot

end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate ENNReal
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

abbrev LC (n : ℕ) := AddMonoidAlgebra ℂ (W n)
def zc (w : W n) : LC n := AddMonoidAlgebra.single w 1
def evalComplexTorus (t : T n) : LC n →+* ℂ := (AddMonoidAlgebra.lift ℂ ℂ (W n)
  { toFun := fun w => mFourier (Multiplicative.toAdd w) t
    map_one' := by simp [mFourier_zero]
    map_mul' := fun a b => by simp [mFourier_add] }).toRingHom
def toC : IntLaurentPolynomialRing n →+* LC n := AddMonoidAlgebra.mapRingHom (W n) (Int.castRingHom ℂ)

theorem evalComplexTorus_single (t : T n) (w : W n) (c : ℂ) :
    evalComplexTorus t (AddMonoidAlgebra.single w c) = c * mFourier w t := by
  simp [evalComplexTorus]

@[simp] theorem evc_zc_eq_mFourier (t : T n) (w : W n) : evalComplexTorus t (zc w) = mFourier w t := by
  simp [zc, evalComplexTorus_single]

@[simp] theorem coeff_toComplex (f : IntLaurentPolynomialRing n) (w : W n) : (toC f).coeff w = f.coeff w := by
  simp [toC]

end SchurFunctorLifts
end
end
