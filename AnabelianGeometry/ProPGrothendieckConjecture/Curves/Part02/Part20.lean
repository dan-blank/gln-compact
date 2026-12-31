import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part21
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Polynomial ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_approx_root_with_teichmuller_leading_term {K₁ K : IntermediateField ℚ_[p] (Qb p)} {e k M : ℕ} {ϖ a : Qb p} (ro : LocalFieldPairCondition K₁ K e k ϖ) (m : a ∈ K₁) (h : ValuationAtLeast₂ a (-(M / e))) : ∃ a' ∈ K, ∃ t, ‖a' ^ p ^ k - a‖ ≤ ‖a‖ / p ∧ ValuationAtLeast₂ a' (-(M / e / p ^ k)) ∧
    PadicElementCondition t ∧ ValuationAtLeast₂ (ϖ ^ M * a' - t) (1 / (e * p ^ k)) ∧ ‖t ^ p ^ k - ϖ ^ (M * p ^ k) * a‖ < 1 := by
  obtain ⟨a', m', e1⟩ := (ro.2.2.2 a m).2
  obtain ⟨-, E0, te, w1, w2, di⟩ := ro.2.1
  have p0 := one_pos.trans (cl_p (p := p))
  have e0 : (0 : ℝ) < e := Nat.cast_pos.2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul E0))
  push_cast at w2 di
  have e2 : ValuationAtLeast₂ (a' ^ p ^ k - a) (-(M / e) + 1) := e1.trans (by rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← hasValuationEq_prime_one, ← norm_mul]; exact cl_mul h hasValuationEq_prime_one.le)
  have e3 : ValuationAtLeast₂ a' (-(M / e / p ^ k)) := cl_root (NeZero.ne (p ^ k)) (by
    convert cl_add (cl_mono e2 (le_add_of_nonneg_right zero_le_one)) h using 1
    · ring
    · push_cast; field_simp)
  have e4 : ValuationAtLeast₂ (ϖ ^ M * a') 0 := by
    convert cl_mul (cl_pow w2.le M) e3 using 1
    field_simp; ring
  obtain ⟨t, t1, t2⟩ : ∃ t, PadicElementCondition t ∧ ‖ϖ ^ M * a' - t‖ < 1 := by
    rcases (cl_0.1 e4).eq_or_lt with h | h
    · obtain ⟨N, ω, a, b, c⟩ := AbsoluteGenusZero.exists_teichmuller_rootOfUnity_near h
      exact ⟨ω, Te_of_pow_eq_one a b, c⟩
    · exact ⟨0, ⟨1, one_ne_zero, by simp [hp.out.ne_zero]⟩, by simpa only [sub_zero]⟩
  have e5 : ValuationAtLeast₂ (ϖ ^ M * a' - t) (1 / (e * p ^ k)) := by
    obtain o | o := eq_or_ne (ϖ ^ M * a' - t) 0
    · exact o ▸ cl_z _
    obtain ⟨n, i⟩ := di _ (sub_mem (mul_mem (pow_mem w1 M) m') (te t t1)) o
    rw [i, Real.rpow_lt_one_iff_of_pos p0, or_iff_left (fun h => h.1.not_gt cl_p), neg_lt_zero, div_pos_iff_of_pos_right (by positivity), Int.cast_pos] at t2
    exact cl_mono i.le (div_le_div_of_nonneg_right (by exact_mod_cast t2.2) (by positivity))
  refine ⟨a', m', t, e1, e3, t1, e5, ?_⟩
  have e6 := norm_lt_one_of_valuation_ge_pos (cl_lip (f := X ^ p ^ k) (s := 0) (fun i => by rw [coeff_X_pow]; split_ifs <;> simp [cl_0]) e4 (cl_te' t1) e5) (by positivity)
  have e7 := norm_lt_one_of_valuation_ge_pos (cl_mul (cl_pow w2.le (M * p ^ k)) e2) (by push_cast; field_simp; simpa using e0)
  refine lt_of_eq_of_lt (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e7 ((norm_neg _).trans_lt e6)))
  simp only [eval_pow, eval_X]
  ring
theorem exists_padicAlgCl_norm_sub_lt (x : ℂ_[p]) {ε : ℝ} (h : 0 < ε) : ∃ a : Qb p, ‖x - a‖ < ε := (UniformSpace.Completion.denseRange_coe.exists_dist_lt x h).imp fun _ h => by rwa [dist_eq_norm] at h
theorem norm_sub_sub_natCast_lt_one_of_primitiveRoot {ζ A : ℂ_[p]} (h : IsPrimitiveRoot ζ p) (a : ‖A‖ ^ p < p) (n : ℕ) : ‖ζ - 1‖ ≤ 1 ∧ ‖(ζ - 1) * A‖ < 1 ∧ ∀ A', 1 + (ζ - 1) * A' = ζ ^ n * (1 + (ζ - 1) * A) → ‖A' - A - n‖ < 1 := by
  have z1 := (norm_eq_one_of_pow_eq_one_of_ne_zero₂ hp.out.ne_zero h.1).le
  have l1 := norm_sub_le_of_norm_le_of_norm_le z1 norm_one.le
  have e : ‖ζ - 1‖ ^ (p - 1) = ‖(p : ℂ_[p])‖ := abv_primitiveRoot_sub_one_pow_eq_abv_prime (v := NormedField.toAbsoluteValue ℂ_[p]) (PadicComplex.isNonarchimedean p) h
  have k {A : ℂ_[p]} (a : ‖A‖ ^ p < p) : ‖(ζ - 1) * A‖ < 1 := lt_of_pow_lt_pow_left₀ p zero_le_one (by
    rw [norm_mul, mul_pow, one_pow]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (norm_nonneg _) l1 (Nat.sub_le p 1)) (by positivity)).trans_lt ?_
    rw [e, padicComplex_norm_prime₄, ← div_eq_inv_mul]
    exact div_prime_lt_one a)
  refine ⟨l1, k a, fun A' q => ?_⟩
  have l0 := sub_ne_zero.2 (h.ne_one hp.out.one_lt)
  have i : ‖∑ i ∈ Finset.range n, (ζ ^ i - 1 ^ i)‖ < 1 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_pow_le_norm_sub₇ z1 norm_one.le i).trans_lt (by simpa using k (A := 1) (by simpa using hp.out.one_lt))
  have j : ‖∑ i ∈ Finset.range n, ζ ^ i‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => norm_pow_le_one_of_norm_le_one₃ z1 i
  convert ultrametric_norm_add_lt₇ i ((norm_mul_le_right_of_norm_le_one j).trans_lt (k a)) using 2
  simp only [Finset.sum_sub_distrib, one_pow, Finset.sum_const, Finset.card_range, nsmul_one]
  refine mul_left_cancel₀ l0 ?_
  linear_combination q - (1 + (ζ - 1) * A) * geom_sum_mul ζ n
theorem prime_rpow_neg_le_rpow_neg {a b : ℝ} (h : b ≤ a) : (p : ℝ) ^ (-a) ≤ (p : ℝ) ^ (-b) := Real.rpow_le_rpow_of_exponent_le cl_p.le (neg_le_neg h)
theorem norm_pow_pow_le_rpow_neg_div {x : ℂ_[p]} {a : ℝ} {j k : ℕ} (h : ‖x‖ ≤ (p : ℝ) ^ (-(a / p ^ (j + k)))) : ‖x ^ p ^ k‖ ≤ (p : ℝ) ^ (-(a / p ^ j)) := by
  have p0 := one_pos.trans (cl_p (p := p))
  refine (norm_pow _ _).trans_le ((pow_le_pow_left₀ (norm_nonneg _) h _).trans_eq ?_)
  rw [← Real.rpow_mul_natCast p0.le]
  congr 1
  push_cast
  field_simp
  ring
theorem coe_padicAlgCl_eq_algebraMap (a : Qb p) : (a : ℂ_[p]) = algebraMap (Qb p) ℂ_[p] a := rfl
theorem norm_coe_padicAlgCl (a : Qb p) : ‖(a : ℂ_[p])‖ = ‖a‖ := PadicComplex.norm_extends p a
theorem norm_galoisExtendCompletion_sub_lt_one {K : IntermediateField ℚ_[p] (Qb p)} (γ : padicAbsGaloisGroup p) (h : Qb p ≃ₐ[K] Qb p) (te : ∀ a, PadicElementCondition a → a ∈ K) (e : ∀ c : Qb p, galoisExtendCompletion γ c = h c) (X : ℂ_[p]) (i : ‖X ^ p - X‖ < 1) : ‖galoisExtendCompletion γ X - X‖ < 1 := by
  obtain ⟨X', o⟩ := exists_padicAlgCl_norm_sub_lt X one_pos
  have x1 := (norm_pow_le_of_norm_pow_sub_self_le i.le le_rfl).2
  have := cl_fix h te (x := X') (by
    rw [← norm_coe_padicAlgCl]
    refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_add_lt₇ (ultrametric_norm_sub_lt₄ i ((norm_pow_sub_pow_le_norm_sub₇ x1 (sub_sub_cancel X X' ▸ norm_sub_le_of_norm_le_of_norm_le x1 o.le) p).trans_lt o)) o)
    simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_pow]; ring)
  rw [← norm_coe_padicAlgCl] at this
  refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_sub_lt₄ (ultrametric_norm_add_lt₇ ((galoisExtendCompletion_norm γ _).trans_lt o) this) o)
  rw [map_sub, e]
  simp only [coe_padicAlgCl_eq_algebraMap, map_sub]; ring
theorem norm_sub_coe_pow_le_rpow_neg {ω : ℂ_[p]} {w : Qb p} {j k n : ℕ} (w1 : ‖(w : ℂ_[p])‖ ≤ 1) (θ2 : (p : ℝ)⁻¹ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ))) (h : ∀ ρ : Qb p, ‖(ρ : ℂ_[p]) ^ p ^ k - ω‖ ≤ (p : ℝ)⁻¹ → ValuationAtLeast₂ (ρ - w) ((n + 1) / p ^ (j + k))) :
    ‖ω - (w : ℂ_[p]) ^ p ^ k‖ ≤ (p : ℝ) ^ (-(n / p ^ j : ℝ)) := by
  have p1 := cl_p (p := p)
  obtain ⟨ω', o⟩ := exists_padicAlgCl_norm_sub_lt ω (inv_pos.2 (one_pos.trans p1))
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ω' (NeZero.pos (p ^ k))
  rw [coe_padicAlgCl_eq_algebraMap, map_pow] at o
  have r1 := (norm_coe_padicAlgCl _).trans_le (h ρ ((norm_sub_rev _ _).trans_le o.le))
  have r2 := norm_add_pow_sub_pow_sub_pow_le (r1.trans (Real.rpow_le_one_of_one_le_of_nonpos p1.le (neg_nonpos.2 (by positivity)))) w1 k
  rw [one_pow, one_div] at r2
  refine le_of_eq_of_le (congrArg norm ?_) (ultrametric_norm_add_le₃ (ultrametric_norm_add_le₃ (o.le.trans θ2) (r2.trans θ2)) ((norm_pow_pow_le_rpow_neg_div r1).trans (prime_rpow_neg_le_rpow_neg (by gcongr; linarith))))
  simp only [coe_padicAlgCl_eq_algebraMap, map_sub, sub_add_cancel]; ring
theorem norm_sub_partial_sum_pow_lt_one {a a' : ℕ → Qb p} {w : Qb p} {X : ℂ_[p]} {B β μ : ℝ} {I k : ℕ} (ag : ∀ i, ‖a i‖ ≤ B) (a2 : ∀ i, ‖a' i ^ p ^ k - a i‖ ≤ ‖a i‖ / p) (β2 : ∀ i, ‖(a' i : ℂ_[p]) * w ^ i‖ ≤ β) (β1 : β ^ p ^ k = B) (cp : B < p)
    (wμ : ValuationAtLeast₂ w μ) (μ0 : 0 ≤ μ) (w3 : ‖(w : ℂ_[p]) ^ p ^ k‖ < 1) (I1 : ∀ i, I ≤ i → 1 < i * μ) (r3 : ‖X - ∑' n, a n * ((w : ℂ_[p]) ^ p ^ k) ^ n‖ < 1) : ‖X - (∑ i ∈ Finset.range I, (a' i : ℂ_[p]) * w ^ i) ^ p ^ k‖ < 1 := by
  have b1 (n) := (norm_coe_padicAlgCl _).trans_le (ag n)
  have B0 := (norm_nonneg _).trans (ag 0)
  have r4 := (norm_sub_sum_range_le_of_hasSum (hasSum_mul_pow_of_norm_le b1 w3) I fun i l => (norm_mul _ _).trans_le (mul_le_mul (b1 i) (show _ ≤ (p : ℝ)⁻¹ by
    rw [pow_right_comm, norm_pow, norm_pow, norm_coe_padicAlgCl, ← norm_pow, ← Real.rpow_neg_one]
    exact (pow_le_of_le_one (norm_nonneg _) (cl_0.1 (cl_mono (cl_pow wμ i) (by positivity))) (NeZero.ne _)).trans (cl_mono (cl_pow wμ i) (I1 i l).le)) (norm_nonneg _) B0)).trans_lt (div_prime_lt_one cp)
  have r5 := (norm_sum_pow_sub_sum_pow_le β2 k I).trans_lt (div_prime_lt_one (β1 ▸ cp))
  have r6 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range I) (by positivity) fun i _ => (norm_mul_le_right_of_norm_le_one (norm_pow_le_one_of_norm_le_one₃ w3.le i)).trans ((norm_coe_padicAlgCl _).trans_le ((a2 i).trans (div_le_div_of_nonneg_right (ag i) p.cast_nonneg)))).trans_lt (div_prime_lt_one cp)
  refine lt_of_eq_of_lt (congrArg norm ?_) (ultrametric_norm_sub_lt₄ (ultrametric_norm_sub_lt₄ (ultrametric_norm_add_lt₇ r3 r4) r5) r6)
  rw [Finset.sum_congr rfl (f := fun i => ((w : ℂ_[p]) ^ p ^ k) ^ i * _) (g := fun i => ((a' i : ℂ_[p]) * w ^ i) ^ p ^ k - a i * ((w : ℂ_[p]) ^ p ^ k) ^ i) fun i _ => by
    simp only [coe_padicAlgCl_eq_algebraMap, map_sub, map_pow]; ring, Finset.sum_sub_distrib]
  ring
end ProPGrothendieck.CurveTowers.C
