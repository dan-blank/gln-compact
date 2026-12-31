import Functoriality.SmallRank.LFunctions.LocalFactors.TubeRationality
section
open Complex Set Filter Topology MvPolynomial
namespace LocalFactorsTheory

lemma coeff_lim (k : ℕ) (D : Polynomial ℂ) {r : ℂ → ℂ} (hr : ContinuousAt r 0) : ∀ A : Polynomial ℂ,
    (∀ᶠ t in 𝓝[≠] (0 : ℂ), t ^ k * D.eval t * r t = A.eval t) → A.coeff k = D.coeff 0 * r 0 := by
  have lim : ∀ (k : ℕ) (A : Polynomial ℂ), (∀ᶠ t in 𝓝[≠] (0 : ℂ), t ^ k * D.eval t * r t = A.eval t) →
      0 ^ k * D.eval 0 * r 0 = A.eval 0 := fun k A h =>
    tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] (0 : ℂ))
      ((((continuousAt_id.pow k).mul D.continuousAt).mul hr).tendsto.mono_left nhdsWithin_le_nhds)
      (A.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  induction k with
  | zero => intro A h; simpa [Polynomial.coeff_zero_eq_eval_zero] using (lim 0 A h).symm
  | succ k ih =>
    intro A h
    obtain ⟨A', rfl⟩ : Polynomial.X ∣ A := Polynomial.X_dvd_iff.2 (by
      simpa [Polynomial.coeff_zero_eq_eval_zero] using (lim _ A h).symm)
    rw [Polynomial.coeff_X_mul]
    refine ih A' ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht h0
    rw [Polynomial.eval_mul, Polynomial.eval_X] at ht
    exact mul_left_cancel₀ h0 (by linear_combination ht)

variable {σ : Type} [Fintype σ] {q : ℝ}

noncomputable def phi (x y : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  aeval fun i => Polynomial.C (Polynomial.C (x i) * Polynomial.X) +
    Polynomial.X * Polynomial.C (Polynomial.C (y i))

omit [Fintype σ] in
lemma phi_eval (x y : σ → ℂ) (u t : ℂ) (T : MvPolynomial σ ℂ) :
    ((phi x y T).map (Polynomial.evalRingHom u)).eval t = eval (fun i => x i * u + t * y i) T := by
  induction T using MvPolynomial.induction_on with
  | C a => simp [phi]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; simp [phi]; left; ring

lemma core (hq : 1 < q) {PD : MvPolynomial σ ℂ} (hD : PD ≠ 0) (z₀ : σ → ℂ) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ ∀ PG : MvPolynomial σ ℂ, ∃ e : Polynomial ℂ,
      ∀ (s : ℂ) (g : (σ → ℂ) → ℂ), ContinuousAt g (fun i => z₀ i + s) →
      (∀ᶠ z in 𝓝 (fun i => z₀ i + s), eval (powerPoint q z) PD * g z = eval (powerPoint q z) PG) →
      e.eval ((q : ℂ) ^ s) = p.eval ((q : ℂ) ^ s) * g (fun i => z₀ i + s) := by
  obtain ⟨y, hy⟩ : ∃ y, eval y PD ≠ 0 := by
    by_contra h; push Not at h; exact hD (MvPolynomial.funext fun x => by simp [h])
  set x := powerPoint q z₀
  have h0 : phi x y PD ≠ 0 := fun h => hy (by simpa [h] using (phi_eval x y 0 1 PD).symm)
  obtain ⟨D₁, e, hn⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ h0 0
  set k := Polynomial.rootMultiplicity 0 (phi x y PD)
  rw [Polynomial.C_0, sub_zero] at e hn
  refine ⟨D₁.coeff 0, fun h => hn (Polynomial.X_dvd_iff.2 h), fun PG => ⟨(phi x y PG).coeff k, ?_⟩⟩
  intro s g hg h
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hl : log (q : ℂ) ≠ 0 := by
    rw [← ofReal_log (zero_le_one.trans hq.le)]; exact_mod_cast (Real.log_pos hq).ne'
  set u := (q : ℂ) ^ s
  let ζ : ℂ → σ → ℂ := fun t i => z₀ i + s + log (1 + t * (y i / (x i * u))) / log q
  have ζ0 : ζ 0 = fun i => z₀ i + s := by funext i; simp [ζ]
  have c1 : ∀ i, ContinuousAt (fun t : ℂ => 1 + t * (y i / (x i * u))) 0 := fun i => by fun_prop
  have ζc : ContinuousAt ζ 0 := continuousAt_pi.2 fun i =>
    continuousAt_const.add (((c1 i).clog (by simp)).div_const _)
  have ζq : ∀ᶠ t in 𝓝 (0 : ℂ), powerPoint q (ζ t) = fun i => x i * u + t * y i := by
    filter_upwards [eventually_all.2 fun i => (c1 i).eventually_ne (y := 0) (by simp)] with t ht
    funext i
    have : x i * u ≠ 0 := mul_ne_zero (q_ne hq _) (q_ne hq _)
    simp only [powerPoint, ζ]
    rw [cpow_add _ _ q0, cpow_add _ _ q0, cpow_def_of_ne_zero q0 (_ / _), mul_div_cancel₀ _ hl,
      exp_log (ht i)]
    change x i * u * _ = _
    rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ this]
  have := coeff_lim k (D₁.map (Polynomial.evalRingHom u)) (r := fun t => g (ζ t))
    (ContinuousAt.comp (by rwa [ζ0]) ζc) ((phi x y PG).map (Polynomial.evalRingHom u)) (by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [ζq, ζc.eventually (ζ0 ▸ h)] with t h1 h2
      rw [phi_eval, ← h1, ← h2, h1, ← phi_eval, e]; simp)
  simpa [ζ0] using this

lemma Laurent.poly (P : MvPolynomial σ ℂ) : Laurent q fun z => eval (powerPoint q z) P := ⟨P, 0, by simp⟩
lemma Laurent.const (c : ℂ) : Laurent (σ := σ) q fun _ => c := ⟨C c, 0, by simp⟩
lemma Laurent.mul {F G : (σ → ℂ) → ℂ} (hF : Laurent q F) (hG : Laurent q G) :
    Laurent q fun z => F z * G z := by
  obtain ⟨P, N, h⟩ := hF; obtain ⟨P', N', h'⟩ := hG
  exact ⟨P * P', N + N', fun z => by rw [map_mul, ← h, ← h']; ring⟩
lemma Laurent.add {F G : (σ → ℂ) → ℂ} (hF : Laurent q F) (hG : Laurent q G) :
    Laurent q fun z => F z + G z := by
  obtain ⟨P, N, h⟩ := hF; obtain ⟨P', N', h'⟩ := hG
  exact ⟨P * (∏ i, X i) ^ N' + P' * (∏ i, X i) ^ N, N + N', fun z => by
    simp only [map_add, map_mul, map_pow, map_prod, eval_X, ← h, ← h']; ring⟩
lemma Laurent.cont (hq : 1 < q) {F : (σ → ℂ) → ℂ} (hF : Laurent q F) : Continuous F := by
  obtain ⟨P, N, h⟩ := hF
  have : F = fun z => eval (powerPoint q z) P / (∏ i, powerPoint q z i) ^ N :=
    funext fun z => eq_div_of_mul_eq (prod_ne hq z N) (h z)
  rw [this]
  exact (continuous_eval_powerPoint hq P).div
    ((continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_qp hq)).pow N)
    fun z => prod_ne hq z N
lemma Laurent.inv_var (hq : 1 < q) (i : σ) : Laurent q fun z : σ → ℂ => (powerPoint q z i)⁻¹ := by
  classical
  refine ⟨∏ j ∈ Finset.univ.erase i, X j, 1, fun z => ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    inv_mul_cancel_left₀ (show powerPoint q z i ≠ 0 from q_ne hq _)]; simp
lemma Laurent.neg_poly (hq : 1 < q) (P : MvPolynomial σ ℂ) : Laurent q fun z => eval (powerPoint q (-z)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using Laurent.const a
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa [powerPoint, cpow_neg] using hp.mul (Laurent.inv_var hq i)
lemma Laurent.pow {F : (σ → ℂ) → ℂ} (hF : Laurent q F) (n : ℕ) : Laurent q fun z => F z ^ n := by
  induction n with
  | zero => simpa using Laurent.const 1
  | succ n ih => simpa [pow_succ] using ih.mul hF
lemma Laurent.mono (hq : 1 < q) (k : σ → ℤ) : Laurent q fun z => ∏ i, powerPoint q z i ^ k i := by
  classical
  have : ∀ S : Finset σ, Laurent q fun z => ∏ i ∈ S, powerPoint q z i ^ k i := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using Laurent.const 1
    | insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      refine Laurent.mul ?_ ih
      obtain ⟨n, h | h⟩ := (k i).eq_nat_or_neg <;> rw [h]
      · simpa using (Laurent.poly (X i)).pow n
      · simpa using (Laurent.inv_var hq i).pow n
  exact this _

lemma Laurent.num (hq : 1 < q) {F : (σ → ℂ) → ℂ} (hF : Laurent q F) (h0 : F ≠ 0) :
    ∃ P : MvPolynomial σ ℂ, P ≠ 0 ∧ ∀ z, eval (powerPoint q z) P ≠ 0 → F z ≠ 0 := by
  obtain ⟨P, N, h⟩ := hF
  refine ⟨P, fun hP => h0 (funext fun z => ?_), fun z hz h1 => hz (by rw [← h, h1, zero_mul])⟩
  have := h z
  rw [hP, map_zero] at this
  exact (mul_eq_zero.1 this).resolve_right (prod_ne hq z N)

lemma ratOn_of (hq : 1 < q) {F A B : (σ → ℂ) → ℂ} {U : Set (σ → ℂ)} (hA : Laurent q A)
    (hB : Laurent q B) (h0 : B ≠ 0) (h : ∀ z ∈ U, F z * B z = A z) : RatOn q F U := by
  obtain ⟨P, N, hP⟩ := hA; obtain ⟨Q, M, hQ⟩ := hB
  refine ⟨P * (∏ i, X i) ^ M, Q * (∏ i, X i) ^ N, mul_ne_zero (fun h1 => h0 (funext fun z => ?_))
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => X_ne_zero i)), fun z hz => ?_⟩
  · have := hQ z
    rw [h1, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (prod_ne hq z M)
  · simp only [map_mul, map_pow, map_prod, eval_X, ← hP, ← hQ, ← h z hz]; ring

lemma RatOn.mulL (hq : 1 < q) {F A : (σ → ℂ) → ℂ} {U : Set (σ → ℂ)} (hF : RatOn q F U)
    (hA : Laurent q A) : RatOn q (fun z => A z * F z) U := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  exact ratOn_of hq (hA.mul (Laurent.poly P)) (Laurent.poly Q)
    (fun h0 => hQ (poly_zero hq (z₀ := 0) (Eventually.of_forall (congrFun h0))))
    fun z hz => by rw [← h z hz, mul_assoc]

omit [Fintype σ] in
lemma RatOn.add {F G : (σ → ℂ) → ℂ} {U : Set (σ → ℂ)} (hF : RatOn q F U) (hG : RatOn q G U) :
    RatOn q (fun z => F z + G z) U := by
  obtain ⟨P, Q, hQ, h⟩ := hF; obtain ⟨P', Q', hQ', h'⟩ := hG
  exact ⟨P * Q' + P' * Q, Q * Q', mul_ne_zero hQ hQ', fun z hz => by
    simp only [map_add, map_mul, ← h z hz, ← h' z hz]; ring⟩

lemma RatOn.neg (hq : 1 < q) {F : (σ → ℂ) → ℂ} {U : Set (σ → ℂ)} (hF : RatOn q F U) :
    RatOn q (fun z => F (-z)) (-U) := by
  obtain ⟨P, Q, hQ, h⟩ := hF
  exact ratOn_of hq (Laurent.neg_poly hq P) (Laurent.neg_poly hq Q)
    (fun h0 => hQ (poly_zero hq (z₀ := 0) (Eventually.of_forall fun z => by
      simpa using congrFun h0 (-z)))) fun z hz => h _ hz

end LocalFactorsTheory
end
section
open Complex Set Filter Topology MvPolynomial
namespace LocalFactorsTheory

theorem laurentEntire : LaurentEntire := by
  rintro q e hq ⟨P, N, h⟩
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have he : e = fun s => P.eval ((q : ℂ) ^ s) / ((q : ℂ) ^ s) ^ N :=
    funext fun s => eq_div_of_mul_eq (pow_ne_zero _ (q_ne hq s)) (h s)
  have d : Differentiable ℂ fun s : ℂ => (q : ℂ) ^ s := differentiable_id.const_cpow (Or.inl q0)
  have hd : Differentiable ℂ e := he ▸ (P.differentiable.comp d).div (d.pow N)
    fun s => pow_ne_zero _ (q_ne hq s)
  have hl := Real.log_pos hq
  have hp : ∀ s, e (s + (2 * Real.pi / Real.log q : ℝ) * I) = e s := fun s => by
    have : (q : ℂ) ^ (s + (2 * Real.pi / Real.log q : ℝ) * I) = (q : ℂ) ^ s := by
      rw [cpow_add _ _ q0, cpow_def_of_ne_zero q0 (_ * _), ← ofReal_log (zero_le_one.trans hq.le)]
      have : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
      rw [ofReal_div, ← mul_assoc, mul_div_cancel₀ _ this]
      push_cast; rw [exp_two_pi_mul_I, mul_one]
    rw [he]; simp only [this]
  exact ⟨hd, hp, per_bdd hd.continuous (by have := Real.pi_pos; positivity) hp⟩

end LocalFactorsTheory
end
