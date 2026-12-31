import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part08

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Filter ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.SurfaceActionLimitTower.A PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
section
variable {K : Type} [NormedField K] [IsUltrametricDist K]
theorem norm_coeff_quotient_mul_pow_le {φ ψ χ : K⟦X⟧} {ρ B C : ℝ} (r : 0 < ρ) (c : 1 ≤ C) (e : φ = ψ * χ) (h : ∀ n, ‖coeff n φ‖ * ρ ^ n ≤ B) (k : ∀ n, ‖coeff n ψ‖ * ρ ^ n ≤ C) (o : 1 ≤ ‖coeff 0 ψ‖) (n : ℕ) :
    ‖coeff n χ‖ * (ρ / C) ^ n ≤ B := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  have b0 : 0 ≤ B := le_trans (by positivity) (h 0)
  have q : 0 < (ρ / C) ^ n := by positivity
  have := congrArg (coeff n) e
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => coeff i ψ * coeff j χ, Finset.sum_range_succ', ← sub_eq_iff_eq_add', Nat.sub_zero, sub_eq_add_neg] at this
  rw [← le_div_iff₀ q]
  refine (le_mul_of_one_le_left (norm_nonneg _) o).trans ?_
  rw [← norm_mul, ← this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((le_div_iff₀ q).2 (le_trans ?_ (h n))) ?_)
  · gcongr; exact div_le_self r.le c
  rw [norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i m => (le_div_iff₀ q).2 ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Finset.mem_range.1 m))
  rw [Nat.add_sub_cancel_left, norm_mul, pow_add, mul_mul_mul_comm]
  refine (mul_le_of_le_one_left (by positivity) ?_).trans (ih j (by omega))
  rw [div_pow, ← mul_div_assoc]
  exact div_le_one_of_le₀ ((k _).trans (le_self_pow₀ c i.succ_ne_zero)) (by positivity)
end
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] (δ : Derivation k F F)
theorem exists_ringHom_taylor_series {K : Type} [Field K] [CharZero K] {R : Subring F} (h : ∀ a ∈ R, δ a ∈ R) {z : F → K} (z1 : z 1 = 1) (hz : ∀ a ∈ R, ∀ b ∈ R, z (a + b) = z a + z b ∧ z (a * b) = z a * z b) :
    ∃ τ : R →+* K⟦X⟧, ∀ a, τ a = PowerSeries.mk fun n => z (δ^[n] a) / n.factorial := by
  let τ : F → K⟦X⟧ := fun a => PowerSeries.mk fun n => z (δ^[n] a) / n.factorial
  have d : ∀ a, derivative (R := K) (τ a) = τ (δ a) := fun a => by
    ext n
    have : (n : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    simp only [coeff_derivative, τ, coeff_mk, Function.iterate_succ_apply, Nat.factorial_succ]
    push_cast; field_simp
  have i : ∀ n, ∀ a ∈ R, δ^[n] a ∈ R := fun n a m => by
    induction n with
    | zero => exact m
    | succ n j => rw [Function.iterate_succ_apply']; exact h _ j
  have ad : ∀ a ∈ R, ∀ b ∈ R, τ (a + b) = τ a + τ b := fun a m b m' => by
    ext n; simp only [τ, map_add, coeff_mk, iterate_map_add, (hz _ (i n a m) _ (i n b m')).1, add_div]
  have mu : ∀ n, ∀ a ∈ R, ∀ b ∈ R, coeff n (τ (a * b)) = coeff n (τ a * τ b) := fun n => by
    induction n with
    | zero => intro a m b m'; simp [τ, (hz a m b m').2]
    | succ n j =>
      intro a m b m'
      refine mul_right_cancel₀ (Nat.cast_add_one_ne_zero n) ?_
      rw [← coeff_derivative, ← coeff_derivative, d, δ.leibniz, Derivation.leibniz, d, d, smul_eq_mul, smul_eq_mul, ad _ (mul_mem m (h b m')) _ (mul_mem m' (h a m)), map_add, map_add, j _ m _ (h b m'), j _ m' _ (h a m)]
      rfl
  refine ⟨.mk' ⟨⟨fun a => τ a, mul_left_cancel₀ (a := τ 1) (fun o => by simpa [τ, z1] using congrArg (coeff 0) o) ?_⟩, fun a b => PowerSeries.ext fun n => mu n _ a.2 _ b.2⟩ fun a b => ad _ a.2 _ b.2, fun _ => rfl⟩
  ext n; simpa using (mu n 1 (one_mem _) 1 (one_mem _)).symm
theorem logDeriv_mul_eq_add_of_ne_zero {a b : F} (a0 : a ≠ 0) (b0 : b ≠ 0) : δ (a * b) / (a * b) = δ a / a + δ b / b := by
  rw [δ.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
theorem derivation_zpow_div {a : F} (a0 : a ≠ 0) (n : ℤ) : δ (a ^ n) / a ^ n = n * (δ a / a) := by
  rw [δ.leibniz_zpow, zpow_sub_one₀ a0, zsmul_eq_mul, smul_eq_mul]; have := zpow_ne_zero n a0; field_simp
theorem derivation_pow_div {a : F} (a0 : a ≠ 0) (n : ℕ) : δ (a ^ n) / a ^ n = n * (δ a / a) := by simpa using derivation_zpow_div δ a0 n
theorem logDeriv_finset_prod_eq_sum {I : Type} (s : Finset I) {f : I → F} (h : ∀ i ∈ s, f i ≠ 0) : δ (∏ i ∈ s, f i) / ∏ i ∈ s, f i = ∑ i ∈ s, δ (f i) / f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n i =>
    rw [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert n, Finset.sum_insert n, logDeriv_mul_eq_add_of_ne_zero δ h.1 (Finset.prod_ne_zero_iff.2 h.2), i h.2]
end
def abvBallAddSubgroup {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {C : ℝ} (c : 1 ≤ C) : AddSubgroup F :=
  ⟨⟨⟨{a | v a ≤ C}, abv_add_le_of_le_of_le na⟩, v.map_zero.trans_le (zero_le_one.trans c)⟩, fun {a} h => (v.map_neg a).trans_le h⟩
end ProPGrothendieck.CurveTowers.O
