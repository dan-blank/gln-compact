import AnabelianGeometry.AbsoluteGrothendieckConjecture.SteinbergSymbols.IntermediateStatements
namespace AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
noncomputable section
section alg
variable {K : Type} [Field K] {m : ℕ}
theorem cls_mul (x y : Kˣ) : cls m (x * y) = cls m x + cls m y := rfl
theorem cls_one : cls m (1 : Kˣ) = 0 := rfl
theorem cls_pow (x : Kˣ) (n : ℕ) : cls m (x ^ n) = n • cls m x := by
  induction n with
  | zero => simp [cls_one]
  | succ n ih => rw [pow_succ, cls_mul, ih, succ_nsmul]
theorem cls_surj (w : UnitsModPowers K m) : ∃ x : Kˣ, cls m x = w := by
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul w)
  exact ⟨x, by unfold cls; rw [hx]; rfl⟩
theorem cls_eq_zero_iff (x : Kˣ) : cls m x = 0 ↔ ∃ s : Kˣ, s ^ m = x := by
  have : cls m x = 0 ↔ (QuotientGroup.mk x : Kˣ ⧸ (powMonoidHom m : Kˣ →* Kˣ).range) = 1 := Iff.rfl
  rw [this, QuotientGroup.eq_one_iff]; rfl
theorem nsmul_self (w : UnitsModPowers K m) : m • w = 0 := by
  obtain ⟨x, rfl⟩ := cls_surj w
  rw [← cls_pow, cls_eq_zero_iff]; exact ⟨x, rfl⟩
theorem cl_zero : cl m (0 : K) = 0 := by simp [cl]
theorem cl_of_ne {x : K} (h : x ≠ 0) : cl m x = cls m (Units.mk0 x h) := by simp [cl, h]
theorem cl_units (x : Kˣ) : cl m (x : K) = cls m x := by rw [cl_of_ne x.ne_zero]; simp
theorem cl_one : cl m (1 : K) = 0 := by simpa [cls_one] using cl_units (m := m) (1 : Kˣ)
theorem cl_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : cl m (x * y) = cl m x + cl m y := by
  rw [cl_of_ne hx, cl_of_ne hy, cl_of_ne (mul_ne_zero hx hy), ← cls_mul, Units.mk0_mul]
theorem cl_inv (x : K) : cl m x⁻¹ = - cl m x := by
  by_cases hx : x = 0
  · simp [hx, cl_zero]
  · have := cl_mul (m := m) hx (inv_ne_zero hx)
    rw [mul_inv_cancel₀ hx, cl_one] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
theorem cl_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : cl m (x / y) = cl m x - cl m y := by
  rw [div_eq_mul_inv, cl_mul hx (inv_ne_zero hy), cl_inv, sub_eq_add_neg]
theorem cl_pow (x : K) (n : ℕ) : cl m (x ^ n) = n • cl m x := by
  by_cases hx : x = 0
  · rcases n with _ | n <;> simp [hx, cl_zero, cl_one]
  · induction n with
    | zero => simp [cl_one]
    | succ n ih => rw [pow_succ, cl_mul (pow_ne_zero _ hx) hx, ih, succ_nsmul]
theorem cl_zpow (x : K) (n : ℤ) : cl m (x ^ n) = n • cl m x := by
  rcases n with n | n
  · simp [cl_pow]
  · rw [zpow_negSucc, cl_inv, cl_pow, negSucc_zsmul]
theorem cl_pow_self (x : K) : cl m (x ^ m) = 0 := by rw [cl_pow, nsmul_self]
theorem cl_surj (w : UnitsModPowers K m) : ∃ x : K, x ≠ 0 ∧ cl m x = w := by
  obtain ⟨x, rfl⟩ := cls_surj w
  exact ⟨x, x.ne_zero, cl_units x⟩
theorem cl_eq_zero_iff {x : K} (hx : x ≠ 0) : cl m x = 0 ↔ ∃ s : K, s ^ m = x := by
  rw [cl_of_ne hx, cls_eq_zero_iff]
  constructor
  · rintro ⟨s, hs⟩; exact ⟨s, by simpa using congrArg Units.val hs⟩
  · rintro ⟨s, hs⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact ⟨1, by ext; simpa using hs⟩
    · have : s ≠ 0 := by rintro rfl; rw [zero_pow h0.ne'] at hs; exact hx hs.symm
      exact ⟨Units.mk0 s this, by ext; simpa using hs⟩
theorem cl_neg (hm : Odd m) (x : K) : cl m (-x) = cl m x := by
  by_cases hx : x = 0
  · simp [hx]
  · have h1 : cl m (-1 : K) = 0 := by rw [← hm.neg_one_pow (α := K), cl_pow_self]
    rw [← neg_one_mul, cl_mul (by simp) hx, h1, zero_add]
end alg
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [IsUltrametricDist K] {ρ : ℝ} {e : ℕ} {ζ : K}
theorem odd_p (h : p ≠ 2) : Odd p := (Fact.out : p.Prime).odd_of_ne_two h
theorem norm_one_sub {x : K} (h : ‖x‖ < 1) : ‖1 - x‖ = 1 := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : K)) (y := -x) (by simpa using h.ne')
  rw [sub_eq_add_neg, this]; simpa using h.le
theorem one_sub_ne {x : K} (h : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h0; have := norm_one_sub h; rw [h0] at this; simp at this
theorem norm_sub_le (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)
theorem cl_mem_U {a : ℕ} {x : K} (h : ‖x‖ ≤ ρ ^ a) : cl p (1 - x) ∈ U p K ρ a :=
  AddSubgroup.subset_closure ⟨x, h, rfl⟩
theorem mem_U (h0 : 0 < ρ) (h1 : ρ < 1) {a : ℕ} (ha : 1 ≤ a) {w : UnitsModPowers K p} :
    w ∈ U p K ρ a ↔ ∃ x : K, ‖x‖ ≤ ρ ^ a ∧ w = cl p (1 - x) := by
  have hlt : ρ ^ a < 1 := pow_lt_one₀ h0.le h1 (by omega)
  refine ⟨fun hw => ?_, fun ⟨x, hx, hw⟩ => hw ▸ cl_mem_U hx⟩
  induction hw using AddSubgroup.closure_induction with
  | mem w hw => exact hw
  | zero => exact ⟨0, by simp; positivity, by simp [cl_one]⟩
  | add w w' _ _ ih ih' =>
    obtain ⟨x, hx, rfl⟩ := ih
    obtain ⟨y, hy, rfl⟩ := ih'
    refine ⟨x + y * (1 - x), ?_, ?_⟩
    · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx ?_)
      rw [norm_mul, norm_one_sub (hx.trans_lt hlt), mul_one]; exact hy
    · rw [← cl_mul (one_sub_ne (hx.trans_lt hlt)) (one_sub_ne (hy.trans_lt hlt))]; congr 1; ring
  | neg w _ ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    have hn := one_sub_ne (hx.trans_lt hlt)
    refine ⟨-x / (1 - x), ?_, ?_⟩
    · rw [norm_div, norm_one_sub (hx.trans_lt hlt), norm_neg, div_one]; exact hx
    · rw [← cl_inv]; congr 1; field_simp; ring
theorem U_anti (h0 : 0 < ρ) (h1 : ρ < 1) {a a' : ℕ} (h : a ≤ a') : U p K ρ a' ≤ U p K ρ a :=
  AddSubgroup.closure_mono fun _ ⟨x, hx, hw⟩ => ⟨x, hx.trans (pow_le_pow_of_le_one h0.le h1.le h), hw⟩
theorem norm_le_of_lt (B : Base p K ρ e ζ) {x : K} {n : ℤ} (h : ‖x‖ < ρ ^ n) : ‖x‖ ≤ ρ ^ (n + 1) := by
  by_cases hx : x = 0
  · rw [hx, norm_zero]; exact (zpow_pos B.pos _).le
  · obtain ⟨k, hk⟩ := B.disc x hx
    rw [hk] at h ⊢
    have : n < k := (zpow_lt_zpow_iff_right_of_lt_one₀ B.pos B.lt).1 h
    exact zpow_le_zpow_right_of_le_one₀ B.pos B.lt.le (by omega)
theorem norm_le_of_lt_nat (B : Base p K ρ e ζ) {x : K} {n : ℕ} (h : ‖x‖ < ρ ^ n) : ‖x‖ ≤ ρ ^ (n + 1) := by
  have := norm_le_of_lt B (n := n) (by simpa using h)
  exact_mod_cast this
theorem cl_top (F : FilB p K ρ e) {x : K} (h : ‖x‖ ≤ ρ ^ (p * e + 1)) : cl p (1 - x) = 0 := by
  obtain ⟨s, hs, -⟩ := F.root 1 x le_rfl h
  rw [← hs, cl_pow_self]
def LC (K : Type) [NormedField K] (m : ℕ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧ ∀ x : K, ‖x‖ ≤ δ → cl m (1 - x) = 0
theorem cl_near {m : ℕ} {δ : ℝ} (h : LC K m δ) {x y : K} (hy : y ≠ 0) (hxy : ‖x - y‖ ≤ δ * ‖y‖) :
    x ≠ 0 ∧ cl m x = cl m y := by
  have hp : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : ‖(y - x) / y‖ ≤ δ := by rw [norm_div, div_le_iff₀ hp, norm_sub_rev]; exact hxy
  have h2 := one_sub_ne (h1.trans_lt h.2.1)
  have h3 : x = y * (1 - (y - x) / y) := by field_simp; ring
  refine ⟨by rw [h3]; exact mul_ne_zero hy h2, ?_⟩
  rw [h3, cl_mul hy h2, h.2.2 _ h1, add_zero]
end
end AbsoluteGrothendieck.LocalSteinbergForms.SteinbergSymbolBasics
