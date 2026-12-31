import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.R
open IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {τ : Qb p ≃ₐ[K] Qb p} {ω w w' D β β₀ ϖ : Qb p} {d c E b n i M k : ℕ} {N ν γ : ℝ} {a A S Ψ : (Qb p)[X]} {R : Set (Qb p)} {t : ℕ → Qb p}
theorem cl_mp (h : ∀ m, τ (a.coeff m) = a.coeff m) : a.map (τ : Qb p →+* Qb p) = a := ext fun m => (coeff_map ..).trans (h m)
theorem map_eval_eq_eval_map_of_map_eq_self (h : a.map (τ : Qb p →+* Qb p) = a) (x : Qb p) : τ (a.eval x) = a.eval (τ x) := by
  conv_rhs => rw [← h, eval_map]
  exact (eval₂_at_apply (τ : Qb p →+* Qb p) x).symm
theorem cl_tail (pr : IsPrimitiveRoot ω d) (nd : ¬ p ∣ d) (f : τ ω = ω) (e : τ D = ω * D) (tw : τ w = w) (ta : ∀ m, τ (a.coeff m) = a.coeff m) (tA : ∀ m, τ (A.coeff m) = A.coeff m) (va : ∀ m, ValuationAtLeast₂ (a.coeff m) (-N))
    (vA : ∀ m, ValuationAtLeast₂ (A.coeff m) 0) (w0 : ValuationAtLeast₂ w 0) (w1 : ValuationAtLeast₂ w' 0) (vD : ValuationAtLeast₂ D ν) (n0 : 0 ≤ ν) (q : ValuationAtLeast₂ (w' - w - D - D ^ 2 * A.eval D) (1 / 4)) (n4 : N ≤ 1 / 4) (l : N * p ^ c ≤ d * ν) (d1 : 1 < d)
    (j k : ℕ) (kc : k ≤ c) (h : j * p ^ k ≡ 1 [MOD d]) : ValuationAtLeast₂ (clB τ ω d j (a.eval w' - a.eval w - (derivative a).eval w * D)) 0 := by
  let H := C w + X + X * X * A
  let G := a.comp H - C (a.eval w) - C ((derivative a).eval w) * X
  have vH : ∀ m, ValuationAtLeast₂ (H.coeff m) 0 := fun m => by
    simpa only [H, coeff_add, add_zero] using cl_add (cl_add (cl_cC w0 m) (valuation_ge_coeff_X_zero m)) (cl_mono (cl_cm (cl_cm valuation_ge_coeff_X_zero valuation_ge_coeff_X_zero) vA m) (by simp))
  have vG : ∀ m, ValuationAtLeast₂ (G.coeff m) (-N) := fun m => by
    simpa only [G, coeff_sub] using cl_sub (cl_sub (valuation_ge_coeff_comp va vH m) (cl_cC (cl_ev va w0) m)) (cl_mono (cl_cm (cl_cC (cl_ev (valuation_ge_coeff_derivative va) w0)) valuation_ge_coeff_X_zero m) (by simp))
  have g1 : G.coeff 1 = 0 := by
    have := coeff_derivative G 0
    rw [coeff_zero_eq_eval_zero] at this
    simpa [G, H, derivative_comp] using this.symm
  have tG : G.map (τ : Qb p →+* Qb p) = G := by
    have := map_eval_eq_eval_map_of_map_eq_self (τ := τ) (a := derivative a) (by rw [← derivative_map, cl_mp ta]) w
    simp [G, H, map_comp, cl_mp ta, cl_mp tA, map_eval_eq_eval_map_of_map_eq_self (cl_mp ta), this, tw]
  rw [show a.eval w' - a.eval w - (derivative a).eval w * D = G.eval D + (a.eval w' - a.eval (H.eval D)) by simp [G, eval_comp]; ring, map_add]
  refine cl_add (chapter18_lemma2 j pr nd f e (fun m => (coeff_map (τ : Qb p →+* Qb p) m).symm.trans (by rw [tG])) fun m o => ?_)
    (chapter18_lemma3 j pr nd (cl_mono (cl_lip va w1 (cl_ev vH (cl_mono vD n0)) (r := 1 / 4) (by convert q using 1; simp [H]; ring)) (by linarith)))
  obtain rfl | m1 := eq_or_ne m 1
  · simpa [g1] using cl_z 0
  have : d ≤ m * p ^ c := (not_lt.1 fun u => m1 (Nat.eq_one_of_mul_eq_one_right (((o.mul_right _).trans h).eq_of_lt_of_lt u d1))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos kc))
  have : (d : ℝ) ≤ m * p ^ c := by exact_mod_cast this
  have u : (0 : ℝ) < p ^ c := pow_pos (one_pos.trans cl_p) c
  exact cl_mono (cl_mul (vG m) (cl_pow vD m)) (by nlinarith [le_of_mul_le_mul_right (l.trans ((mul_le_mul_of_nonneg_right this n0).trans_eq (mul_right_comm _ _ _))) u])
theorem cl_R (mo : IsModelPolynomialWithSmallRoots K E b n d β S Ψ R) (σ : Qb p ≃ₐ[K] Qb p) : ∀ z ∈ adjoin K R, σ z ∈ adjoin K R := by
  refine (adjoin_le_iff (T := (adjoin K R).comap σ.toAlgHom)).2 fun z m => subset_adjoin _ _ ?_
  obtain ⟨-, c, -, -, -, -, k, -, -, -, -, -, rfl⟩ := mo
  refine ⟨(map_eval_eq_eval_map_of_map_eq_self ?_ z).symm.trans (by rw [m.1, map_zero]), (cl_iso σ z).trans_lt m.2⟩
  simp [cl_mp fun i => cl_K σ (c i).1, cl_mp fun i => cl_K σ (c i).2.1, cl_K σ k]
theorem cl_w (tw : τ w = w) : ∀ z ∈ K⟮w⟯, τ z = z := fun _ m =>
  (mem_fixedField_iff _ _).1 ((adjoin_simple_le_iff (K := fixedField (MulAction.stabilizer (Qb p ≃ₐ[K] Qb p) w))).2 ((mem_fixedField_iff _ w).2 fun _ h => h) m) τ tw
variable {F : IntermediateField K (Qb p)} {ρ : ℝ} (ba : Ba K E ϖ) (g0 : 0 < γ) (g1 : γ ≤ 1)
theorem mem_nearPowerRing_of_valuation_ge_sub {x s : Qb p} (h : PadicElementCondition s) (v : ValuationAtLeast₂ (x - s) γ) : x ∈ clO F i ba.1 g0 g1 := ⟨by simpa using cl_add (cl_mono v g0.le) (cl_te' h), nearPower_of_valuation_ge_sub (cl_Pt ba.2.2.1 h γ) v⟩
theorem coeff_derivative_mem_subsemiring {S : Type} [SetLike S (Qb p)] [SubsemiringClass S (Qb p)] {O : S} (h : ∀ m, a.coeff m ∈ O) (m : ℕ) : (derivative a).coeff m ∈ O :=
  coeff_derivative a m ▸ mul_mem (h _) (add_mem (natCast_mem O m) (one_mem O))
include g0 g1 in
theorem hasValuationEq_derivative_eval_leading_term (h : ∀ m, PadicElementCondition (t m) ∧ ValuationAtLeast₂ (a.coeff m - t m) γ) (le : IsLeast {j | ¬ p ∣ j + 1 ∧ t (j + 1) ≠ 0} k) (vw : HasValuationEq w ρ) (r0 : 0 < ρ) (l : k * ρ < γ) : HasValuationEq ((derivative a).eval w) (k * ρ) := by
  have va : ∀ m, ValuationAtLeast₂ (a.coeff m) 0 := fun m => by simpa using cl_add (cl_mono (h m).2 g0.le) (cl_te' (h m).1)
  have u : HasValuationEq ((derivative a).coeff k) 0 := by simpa [coeff_derivative] using Ve_mul (cl_near (hasValuationEq_zero_of_padicElementCondition (h _).1 le.1.2) (h _).2 g0) (hasValuationEq_natCast_zero_of_not_dvd le.1.1)
  refine cl_near (r := min γ (k * ρ + ρ)) (by simpa using Ve_mul u (cl_epow vw k)) ?_ (lt_min l (by linarith))
  rw [← eval_monomial, ← eval_sub, eval_eq_sum_range]
  refine cl_sum fun m _ => ?_
  rw [coeff_sub, coeff_monomial]
  split_ifs with e
  · simpa [e] using cl_z _
  rw [sub_zero]
  obtain o | o := lt_or_gt_of_ne e
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast o
    exact cl_mono (cl_mul (valuation_ge_coeff_derivative va m) (cl_pow vw.le m)) ((min_le_right _ _).trans (by nlinarith))
  refine cl_mono (cl_mul (r := γ) ?_ (cl_pow vw.le m)) ((min_le_left _ _).trans (le_add_of_nonneg_right (by positivity)))
  rw [coeff_derivative, ← Nat.cast_add_one]
  by_cases z : t (m + 1) = 0
  · simpa [z] using cl_mul (h (m + 1)).2 (cl_nat (m + 1))
  obtain ⟨s, q⟩ : p ∣ m + 1 := by_contra fun q => o.not_ge (le.2 ⟨q, z⟩)
  rw [q, Nat.cast_mul]
  exact cl_mono (cl_mul (va _) (cl_mul hasValuationEq_prime_one.le (cl_nat s))) (by simpa)
end ProPGrothendieck.CurveTowers.R
