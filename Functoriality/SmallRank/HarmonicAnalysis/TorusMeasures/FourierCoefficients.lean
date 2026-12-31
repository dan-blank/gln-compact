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

theorem ev_eq_sum (t : T n) (f : IntLaurentPolynomialRing n) :
    ev t f = ∑ w ∈ f.coeff.support, (f.coeff w : ℂ) * mFourier w t := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (AddMonoidAlgebra.single w (f.coeff w) : IntLaurentPolynomialRing n) = (f.coeff w) • laurentMonomial₃ w := by
    simp [laurentMonomial₃]
  rw [this, map_zsmul, evalTorus_monomial]; simp

theorem continuous_mFourier_weight (w : W n) : Continuous fun t : T n => mFourier w t := (mFourier w).continuous

theorem memLp_of_continuous {g : T n → ℂ} (hg : Continuous g) (p) : MemLp g p (dz n) :=
  MemLp.of_bound hg.aestronglyMeasurable ‖(⟨g, hg⟩ : C(T n, ℂ))‖
    (ae_of_all _ fun x => ContinuousMap.norm_coe_le_norm (⟨g, hg⟩ : C(T n, ℂ)) x)

theorem integrable_of_continuous {g : T n → ℂ} (hg : Continuous g) : Integrable g (dz n) :=
  memLp_one_iff_integrable.1 (memLp_of_continuous hg 1)

theorem memLp_ev (f : IntLaurentPolynomialRing n) (p) : MemLp (fun t => ev t f) p (dz n) :=
  memLp_of_continuous (continuous_ev f) p

theorem integral_mFourier_torusHaar (w : W n) : ∫ t, mFourier w t ∂dz n = if w = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_mFourier (d := Fin n))) 0 w
  rw [ContinuousMap.inner_toLp] at h
  simp only [mFourier_zero, ContinuousMap.one_apply, map_one, mul_one] at h
  have h' : ∫ t, mFourier w t ∂dz n = if (0 : W n) = w then 1 else 0 := h
  rw [h']; simp [eq_comm]

theorem integral_ev (f : IntLaurentPolynomialRing n) : ∫ t, ev t f ∂dz n = f.coeff 0 := by
  simp only [ev_eq_sum]
  rw [integral_finsetSum _ fun w _ => (integrable_of_continuous (continuous_mFourier_weight w)).const_mul _]
  simp only [integral_const_mul, integral_mFourier_torusHaar]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finsupp.mem_support_iff]
  split_ifs with h
  · rfl
  · simp [not_not.1 h]

theorem coeff_mul_laurent_monomial (f : IntLaurentPolynomialRing n) (a b : W n) : (f * laurentMonomial₃ a).coeff b = f.coeff (b - a) := by
  have := AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (x := f) (r := (1 : ℤ)) (m := a) (m₁ := b) (b - a)
    (fun _ _ => eq_sub_iff_add_eq.symm)
  simpa [laurentMonomial₃] using this

theorem fourierCoeff_eval_eq_coeff (f : IntLaurentPolynomialRing n) (β : W n) : fc (fun t => ev t f) β = f.coeff β := by
  unfold fc
  simp only [← map_mul, integral_ev, coeff_mul_laurent_monomial]
  simp

theorem torusFourierCoeff_congr_ae {f g : T n → ℂ} (h : f =ᵐ[dz n] g) (β : W n) : fc f β = fc g β := by
  unfold fc
  exact integral_congr_ae (h.mono fun t ht => by simp only [ht])

end SchurFunctorLifts
end
end
