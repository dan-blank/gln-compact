import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section18.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)}
theorem exists_aut_moving_artinSchreier_root (ca : NonPowerTermRamifies) {τ : Qb p ≃ₐ[K] Qb p} {ω : Qb p} {d E : ℕ} {ϖ : Qb p} (ba : Ba K E ϖ) {Z : Subgroup (Qb p ≃ₐ[K] Qb p)} (z : Z.Normal) (tz : τ ∈ Z) {F₁ F₂ : IntermediateField K (Qb p)} {c : ℕ} {l N s : ℝ} {A L Y : Qb p}
    (df : FiniteDimensional K F₁) (le : F₁ ≤ F₂) (fr : Module.finrank K F₂ = Module.finrank K F₁ * d) (st : ∀ a ∈ F₂, τ a ∈ F₂ ∧ (τ a = a ↔ a ∈ F₁)) (pr : IsPrimitiveRoot ω d) (f : τ ω = ω) (nd : ¬ p ∣ d) (cd : p ^ c < d)
    (a : A ∈ F₂) (e : τ L = ω * L) (n0 : 0 < N) (g4 : N < 1 / 4) (va : ValuationAtLeast₂ A (-N)) (vb : ∀ j k, k ≤ c → j * p ^ k ≡ 1 [MOD d] → ValuationAtLeast₂ (clB τ ω d j (A - L)) 0)
    (vl : HasValuationEq L s) (l0 : 0 < l) (sl : s < -(N / p + l)) (pw : ∀ y ∈ F₂, ¬ ValuationAtLeast₂ (L / y ^ p ^ (c + 1) - 1) l) (y : Y ^ p - Y = A) :
    ∃ σ ∈ Z, (∀ a ∈ F₂, σ a = a) ∧ ‖σ Y - Y‖ = 1 := by
  have p1 := cl_p (p := p)
  have s0 : s < 0 := sl.trans (neg_lt_zero.2 (by positivity))
  obtain ⟨U, hU⟩ := IsAlgClosed.exists_root (X ^ p - (X + C (τ A - A))) (by
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_add_C]; simpa using hp.out.one_lt)]; simpa using hp.out.ne_zero)
  replace hU : U ^ p - U = τ A - A := by
    simp only [IsRoot, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hU; linear_combination hU
  have B := fun j => chapter18_lemma1 j pr nd f (m := 1) (x := L) (by simpa)
  have b1 : ValuationAtLeast₂ (clB τ ω d 1 A - L) 0 := by simpa [B, Nat.ModEq.refl] using vb 1 0 c.zero_le (by simpa using Nat.ModEq.refl 1)
  obtain ⟨g, g1, g2⟩ := ca p K E ϖ F₁ F₂ τ d c l N ω A (clB τ ω d 1 A - L) U (clB τ ω d · A) ba df le fr st pr nd cd a
    (fun j => mul_inv_cancel_left₀ (cl_ne (hasValuationEq_natCast_zero_of_not_dvd nd)) _) l0 n0 g4 va (fun j k k1 k2 h => by
      have : ¬ 1 ≡ j [MOD d] := fun o => by
        have i := Nat.one_lt_pow (n := k) (by omega) hp.out.one_lt
        have := (Nat.pow_le_pow_right hp.out.pos k2).trans_lt cd
        exact i.ne' (Nat.ModEq.eq_of_lt_of_lt (by simpa using (o.mul_right (p ^ k)).trans h) this (i.trans this))
      simpa [B, this] using vb j k k2 h) b1 (by rwa [sub_sub_cancel]) (fun h => (cl_le h (cl_near vl b1 s0)).not_gt sl) hU
  have k : p * -(N / p) = -N := by field
  have k' : -(N / p) ≤ 0 := neg_nonpos.2 (by positivity)
  have y1 := cl_as (k ▸ va) k' y
  have y2 := cl_sub (valuation_ge_map_automorphism τ y1) y1
  have h1 := cl_df ba.2.2.1 τ (valuation_ge_map_automorphism g y1) y1 (by linarith) (by rw [← map_pow, ← map_sub, y, g1 A a]; simp)
  have h2 := cl_df ba.2.2.1 g (cl_as (k ▸ cl_sub (valuation_ge_map_automorphism τ va) va) k' hU) y2 (by linarith) (by
    refine lt_of_eq_of_lt (congrArg _ ?_) (norm_lt_one_of_valuation_ge_pos (Vg_add_pow_pow_sub y2 y1 1) (by rw [pow_one]; linarith))
    simp only [hU, ← y, map_sub, map_pow, pow_one, sub_add_cancel]; ring)
  refine ⟨g⁻¹ * τ⁻¹ * g * τ, mul_mem (z.conj_mem' _ (inv_mem tz) g) tz, fun b o => g.symm_apply_eq.2 (τ.symm_apply_eq.2 (by rw [g1 b o]; exact g1 _ (st b o).1)), ?_⟩
  rw [← cl_iso (τ * g), ← g2]
  refine norm_eq_of_norm_sub_lt_norm₃ (g2 ▸ lt_of_eq_of_lt ((norm_neg _).symm.trans (congrArg _ ?_)) ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)))
  simp; ring
variable (F : IntermediateField K (Qb p)) (i : ℕ) {δ γ l : ℝ} (d0 : 0 < δ) {x w : Qb p}
def powersUpToPrincipalUnit : Submonoid (Qb p) where
  carrier := {x | ∃ y ∈ F, ValuationAtLeast₂ (x / y ^ p ^ i - 1) δ}
  one_mem' := ⟨1, one_mem F, by simpa using cl_z δ⟩
  mul_mem' := fun ⟨y, m, u⟩ ⟨z, n, v⟩ => ⟨y * z, mul_mem m n, by
    convert cl_add (cl_add u v) (cl_mono (cl_mul u v) (le_add_of_nonneg_left d0.le)) using 1
    ring⟩
variable {F i d0}
theorem inv_mem_powersUpToPrincipalUnit (h : x ∈ powersUpToPrincipalUnit F i d0) : x⁻¹ ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨y, m, u⟩ := h
  have v := cl_near (cl_e0.2 norm_one) u d0
  refine ⟨y⁻¹, inv_mem m, ?_⟩
  convert cl_mul (cl_neg u) (cl_inv v).le using 1
  · rw [neg_sub, sub_mul, mul_inv_cancel₀ (cl_ne v)]; ring
  · ring
theorem mem_powersUpToPrincipalUnit_of_vg_sub_one (h : ValuationAtLeast₂ (x - 1) δ) : x ∈ powersUpToPrincipalUnit F i d0 := ⟨1, one_mem F, by simpa⟩
theorem pow_prime_pow_mem_powersUpToPrincipalUnit (h : x ∈ F) (o : x ≠ 0) {n : ℕ} (l : i ≤ n) : x ^ p ^ n ∈ powersUpToPrincipalUnit F i d0 :=
  ⟨x ^ p ^ (n - i), pow_mem h _, by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel l, div_self (pow_ne_zero _ o), sub_self]; exact cl_z δ⟩
theorem mem_powersUpToPrincipalUnit_of_mem_clO {o : p ≠ 2} {d1 : δ ≤ 1} (h : x ∈ clO F i o d0 d1) (u : HasValuationEq x 0) : x ∈ powersUpToPrincipalUnit F i d0 := by
  obtain ⟨y, m, q⟩ := h.2
  have v := cl_near u (neg_sub x _ ▸ cl_neg q) d0
  exact ⟨y, m, by rw [div_sub_one (cl_ne v), div_eq_mul_inv]; simpa using cl_mul q (cl_inv v).le⟩
theorem vg_eval_of_vg_coeff {f : (Qb p)[X]} (h : ∀ m, ValuationAtLeast₂ (f.coeff m) 0) (k : ∀ m : ℕ, m * l < γ → ValuationAtLeast₂ (f.coeff m) γ) (v : ValuationAtLeast₂ w l) (l0 : 0 ≤ l) : ValuationAtLeast₂ (f.eval w) γ := by
  rw [eval_eq_sum_range]
  refine cl_sum fun m _ => (lt_or_ge (m * l) γ).elim (fun o => cl_mono (cl_mul (k m o) (cl_pow v m)) (le_add_of_nonneg_right (by positivity))) fun o => cl_mono (cl_mul (h m) (cl_pow v m)) (by linarith)
variable {E b n d A : ℕ} {ϖ β ω : Qb p} {Ψ : (Qb p)[X]} {R : Set (Qb p)}
end ProPGrothendieck.CurveTowers.T.R
