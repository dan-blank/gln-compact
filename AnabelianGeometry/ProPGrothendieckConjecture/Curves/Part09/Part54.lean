import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Finset
open AbsoluteGrothendieck.L0 (Qb)
theorem sh_bd {k K F : Type} [CommRing k] [Field K] [Field F] [Algebra k F] [Algebra K F] [IsGalois K F] (E : IntermediateField K F) [FiniteDimensional K E]
    {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (hσ : ∀ (σ : F ≃ₐ[K] F) a, v (σ a) = v a) (D : Derivation k F F)
    (hD : ∀ t : K, v (D (algebraMap _ _ t)) ≤ v (algebraMap _ _ t)) : ∃ C, ∀ a ∈ E, v (D a) ≤ C * v a := by
  classical
  have tr : ∀ a : E, v (algebraMap K F (Algebra.trace K E a)) ≤ v a := fun a => by
    have e : minpoly K a = minpoly K a.1 := IntermediateField.minpoly_eq a
    rw [trace_eq_sum_roots (F := F) (e ▸ Normal.splits inferInstance a.1), e]
    refine (na.nsmul_le (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim | (apply MeasureTheory.MemLp.aestronglyMeasurable; solve_by_elim) | (apply Continuous.aestronglyMeasurable; solve_by_elim) | (refine Measurable.aemeasurable ?_; first | exact measurable_mul_const _ | exact measurable_const_mul _ | apply MeasurableEquiv.measurable | apply Homeomorph.measurable | (apply Continuous.measurable; solve_by_elim)))).trans (Multiset.sum_induction (fun y => v y ≤ v a.1) _ (fun _ _ x y => (na _ _).trans (max_le x y)) (by simp) fun y m => ?_)
    obtain ⟨σ, o⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic a.1) (Polynomial.mem_aroots.1 m).2
    rw [← o, hσ]
  let b := Module.finBasis K E
  refine ⟨∑ i, v (b i) * (v (D (b.traceDual i)) + v (b.traceDual i)), fun a m => ?_⟩
  have e : a = ∑ i, algebraMap K F (Algebra.trace K E (⟨a, m⟩ * b i)) * b.traceDual i := by
    have := congrArg Subtype.val (b.traceDual.sum_repr ⟨a, m⟩)
    simp only [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, AddSubmonoidClass.coe_finsetSum, Algebra.smul_def] at this
    exact this.symm
  conv_lhs => rw [e, map_sum]
  rw [sum_mul]
  refine (v.sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  have t := tr (⟨a, m⟩ * b i)
  have t' := (hD _).trans t
  rw [MulMemClass.coe_mul, v.map_mul] at t t'
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  refine (v.add_le _ _).trans ?_
  rw [v.map_mul, v.map_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right t (v.nonneg _)) (mul_le_mul_of_nonneg_left t' (v.nonneg _))).trans_eq ?_
  ring
theorem sh_ext {R S K : Type} [CommRing R] [CommRing S] [Field K] [IsAlgClosed K] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S] (f : R →+* K) :
    ∃ g : S →+* K, ∀ r, g (algebraMap R S r) = f r := by
  have := RingHom.ker_isPrime f
  obtain ⟨Q, _, _⟩ := Ideal.nonempty_primesOver (S := S) (RingHom.ker f)
  let _ : Algebra (R ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) K := Module.isTorsionFree_iff_algebraMap_injective.2 (RingHom.kerLift_injective f)
  have : Algebra.IsAlgebraic (R ⧸ RingHom.ker f) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  have : Module.IsTorsionFree (R ⧸ RingHom.ker f) (S ⧸ Q) := Module.isTorsionFree_iff_algebraMap_injective.2 (FaithfulSMul.algebraMap_injective _ _)
  let g : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker f] K := IsAlgClosed.lift
  exact ⟨g.toRingHom.comp (Ideal.Quotient.mk Q), fun r => g.commutes (Ideal.Quotient.mk _ r)⟩
theorem sh_fac {p : ℕ} [Fact p.Prime] (n : ℕ) : ((p : ℝ) ^ n)⁻¹ ≤ ‖(n.factorial : ℂ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 n.factorial_ne_zero), Padic.valuation_natCast,
    zpow_neg, zpow_natCast]
  have : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ this (padicValNat_factorial_le p n))
theorem sh_term {K : Type} [NormedField K] {t c : K} {ρ w : ℝ} {n : ℕ} (r : 0 < ρ) (h : ‖t‖ * ρ ^ n ≤ w) : ‖t * c ^ n‖ ≤ w * (‖c‖ / ρ) ^ n := by
  rw [norm_mul, norm_pow, show ‖t‖ * ‖c‖ ^ n = ‖t‖ * ρ ^ n * (‖c‖ / ρ) ^ n by rw [div_pow]; field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)
theorem sh_tay {B K : Type} [CommRing B] [NormedField K] [CompleteSpace K] [CharZero K] (d : B →+ B) (le : ∀ a b, d (a * b) = a * d b + d a * b) (z : B →+* K) (w : B → ℝ)
    {ρ : ℝ} (h : ∀ a n, ‖z (d^[n] a) / n.factorial‖ * ρ ^ n ≤ w a) {c : K} (hc : ‖c‖ < ρ) :
    ∃ f : B →+* K, ∀ a, HasSum (fun n => z (d^[n] a) / n.factorial * c ^ n) (f a) ∧ (d (d a) = 0 → f a = z a + z (d a) * c) := by
  have r := (norm_nonneg c).trans_lt hc
  have su : ∀ a, Summable fun n => ‖z (d^[n] a) / n.factorial * c ^ n‖ := fun a => .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => sh_term r (h a n))
    ((summable_geometric_of_lt_one (by positivity) ((div_lt_one r).2 hc)).mul_left _)
  have two : ∀ a, d (d a) = 0 → ∑' n, z (d^[n] a) / n.factorial * c ^ n = z a + z (d a) * c := fun a e => by
    rw [tsum_eq_sum (s := range 2) fun n o => ?_]
    · simp [sum_range_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (not_lt.1 (mt mem_range.2 o))
    simp [Function.iterate_succ_apply, e, iterate_map_zero]
  have d1 : d 1 = 0 := by simpa using le 1 1
  have it : ∀ n a b, d^[n] (a * b) = ∑ i ∈ antidiagonal n, n.choose i.1 • (d^[i.1] a * d^[i.2] b) := fun n a b => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_antidiagonal_choose_succ_nsmul (fun i j => d^[i] a * d^[j] b) n]
      simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, le, smul_add, sum_add_distrib, add_right_inj]
      exact sum_congr rfl fun i m => by rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 m).symm]
  refine ⟨{ toFun := fun a => ∑' n, z (d^[n] a) / n.factorial * c ^ n
            map_one' := by rw [two 1 (by simp [d1])]; simp [d1]
            map_zero' := by rw [two 0 (by simp)]; simp
            map_add' := fun a b => by
              rw [← (su a).of_norm.tsum_add (su b).of_norm]
              exact tsum_congr fun n => by rw [iterate_map_add, map_add]; ring
            map_mul' := fun a b => by
              rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (su a) (su b)]
              refine tsum_congr fun n => ?_
              rw [it, map_sum, sum_div, sum_mul]
              refine sum_congr rfl fun ⟨i, j⟩ m => ?_
              obtain rfl : i + j = n := mem_antidiagonal.1 m
              have := fun n : ℕ => (Nat.cast_ne_zero (R := K)).2 n.factorial_ne_zero
              have a1 := this i
              have a2 := this j
              have a3 := this (i + j)
              rw [map_nsmul, map_mul, nsmul_eq_mul, Nat.cast_add_choose]
              field_simp
              ring }, fun a => ⟨(su a).of_norm.hasSum, two a⟩⟩
end ProPGrothendieck.CurveTowers.O
