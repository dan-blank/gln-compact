import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.InvarianceUnderPowers
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.ProfiniteGroups

noncomputable section
namespace ProPGrothendieck.MultiplicityOne₅
open Filter Topology NormedSpace
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [NormedRing A] [NormedAlgebra ℂ_[p] A]
variable (p) in
def IsPadicLogarithm (u L : A) : Prop := ∃ f : ℂ_[p] → A, (∀ s : ℕ, f s = u ^ s) ∧ HasDerivAt f L 0 ∧ ContinuousOn f (Metric.closedBall 0 1) ∧ ∀ a b, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → f (a + b) = f a * f b
theorem norm_natCast_padicComplex_le_one₅ (s : ℕ) : ‖(s : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ s
theorem eventually_exists_isPadicLogarithm [CompleteSpace A] : ∀ᶠ u : A in 𝓝 1, ∃ L, IsPadicLogarithm p u L ∧ (∀ x, x * L = 0 → x * u = x) ∧ ∀ x, Commute L x → Commute u x := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.out.pos
  have r : 0 < (expSeries ℂ_[p] A).radius := lt_of_lt_of_le (by simpa using hp.out.pos) (FormalMultilinearSeries.le_radius_of_bound _ (max 1 ‖(1 : A)‖) (r := (p : NNReal)⁻¹) fun n => by
    rw [expSeries, norm_smul, mul_right_comm, ← map_natCast (zC p), norm_inv, HyperbolicCurves.e1_iso.norm_map_of_map_zero (map_zero _), PadicInt.norm_def, PadicInt.coe_natCast, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
    simpa [← div_eq_mul_inv, div_le_one (pow_pos p0 n)] using pow_le_pow_right₀ (Nat.one_le_cast.2 hp.out.one_le : (1 : ℝ) ≤ p) (padicValNat_factorial_le p n))
  have := (show HasStrictFDerivAt exp ((ContinuousLinearEquiv.refl ℂ_[p] A : A →L[ℂ_[p]] A)) 0 from hasStrictFDerivAt_exp_zero_of_radius_pos r).map_nhds_eq_of_equiv
  rw [← exp_zero, ← this]
  refine mem_of_superset (image_mem_map (Metric.eball_mem_nhds 0 r)) ?_
  rintro _ ⟨L, m, rfl⟩
  have b (t : ℂ_[p]) (o : ‖t‖ ≤ 1) : t • L ∈ Metric.eball (0 : A) (expSeries ℂ_[p] A).radius := lt_of_le_of_lt (show edist (t • L) 0 ≤ edist L 0 by
    simpa [edist_zero_right, enorm_le_iff_norm_le, norm_smul] using mul_le_of_le_one_left (norm_nonneg L) o) m
  have a (s t : ℂ_[p]) (o : ‖s‖ ≤ 1) (o' : ‖t‖ ≤ 1) : exp ((s + t) • L) = exp (s • L) * exp (t • L) := add_smul s t L ▸ exp_add_of_commute_of_mem_ball (((Commute.refl L).smul_left s).smul_right t) (b s o) (b t o')
  refine ⟨L, ⟨fun t => exp (t • L), fun s => s.rec (by simp) fun s k => by simp only [Nat.cast_succ, a _ _ (norm_natCast_padicComplex_le_one₅ s) norm_one.le, k, one_smul, pow_succ], by simpa using hasDerivAt_exp_smul_const_of_mem_ball L 0 (b 0 (by simp)),
    continuousOn_exp.comp (by fun_prop) fun t o => b t (by simpa using o), a⟩, fun x o => ((expSeries_hasSum_exp_of_mem_ball' L m).mul_left x).unique ?_, fun x => Commute.exp_left⟩
  simpa using hasSum_single (f := fun n : ℕ => x * (n.factorial⁻¹ : ℂ_[p]) • L ^ n) 0 (by rintro (_ | n) <;> simp [pow_succ', ← mul_assoc, o])
theorem exists_bilinear_eq_sum_mul {K B C : Type} [Field K] [AddCommGroup B] [Module K B] [FiniteDimensional K B] [AddCommGroup C] [Module K C] (m : B →ₗ[K] C →ₗ[K] K) : ∃ (n : ℕ) (a : Fin n → B →ₗ[K] K) (b : Fin n → C →ₗ[K] K), ∀ x y, m x y = ∑ i, a i x * b i y :=
  ⟨_, (Module.finBasis K B).coord, fun i => m (Module.finBasis K B i), fun x y => by
    nth_rw 1 [← (Module.finBasis K B).sum_repr x]
    simp [-Module.Basis.sum_repr]⟩
end ProPGrothendieck.MultiplicityOne₅
