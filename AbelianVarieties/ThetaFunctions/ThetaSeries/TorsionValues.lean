import AbelianVarieties.ThetaFunctions.ThetaSeries.Sections

namespace AnalyticThetaSeries.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : V n → ℂ} {m : ℕ}

namespace ThetaTorsionValues

theorem ex_add (s t : ℂ) : ex (s + t) = ex s * ex t := by rw [ex, ex, ex, mul_add, exp_add]

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_ne (t : ℂ) : ex t ≠ 0 := exp_ne_zero _

theorem ex_int (k : ℤ) : ex k = (-1) ^ k := by rw [ex, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem ex_congr {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : ex s = ex t := by
  rw [h, ex_add, show (2 * k : ℂ) = (2 * k : ℤ) by push_cast; rfl, ex_int, _root_.zpow_mul]
  simp

theorem ex_alg (r : ℚ) : IsAlgebraic ℚ (ex r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [ex, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num * (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ), ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : V n) (l l' : (n → ℤ) × (n → ℤ))

theorem sym_add_left : sym (a + b) c = sym a c + sym b c := by simp [sym]; ring
theorem sym_add_right : sym a (b + c) = sym a b + sym a c := by simp [sym]; ring
theorem sym_smul_left (t : ℝ) : sym (t • a) b = t * sym a b := by simp [sym]; ring
theorem sym_smul_right (t : ℝ) : sym a (t • b) = t * sym a b := by simp [sym]; ring
theorem sym_neg_left : sym (-a) b = -sym a b := by simp [sym]; ring
theorem sym_swap : sym a b = -sym b a := by simp [sym, dotProduct_comm]
theorem sym_self : sym a a = 0 := by simp [sym, dotProduct_comm]

theorem sym_lat : sym (lat l) (lat l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [sym, lat, dotProduct]

omit [Fintype n] in
theorem lat_add : lat (l + l') = lat l + lat l' := by ext <;> simp [lat]

omit [Fintype n] in
theorem lat_smul (k : ℤ) : lat (k • l) = (k : ℝ) • lat l := by ext <;> simp [lat]

omit [Fintype n] in
theorem lat_zero : lat (0 : (n → ℤ) × (n → ℤ)) = 0 := by ext <;> simp [lat]

theorem tr_zero (F : V n → ℂ) : tr 1 0 F = F := by funext a; simp [tr, sym, ex]

theorem tr_smul (z : ℂ) (F : V n → ℂ) : tr 1 a (z • F) = z • tr 1 a F := by
  funext a; simp [tr]; ring

theorem tr_sum {ι : Type} (s : Finset ι) (F : ι → V n → ℂ) :
    tr 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, tr 1 a (F i) := by
  funext a; simp [tr, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : V n}

theorem rat_lat (l : (n → ℤ) × (n → ℤ)) : IsRat (lat l) := ⟨1, l, one_ne_zero, by simp⟩

theorem rat_add (ha : IsRat a) (hb : IsRat b) : IsRat (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [lat_add, lat_smul, lat_smul, ← h₂, ← h₄]
  push_cast
  module

theorem rat_smul (ha : IsRat a) (k : ℤ) : IsRat ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [lat_smul, ← h₂, smul_comm]⟩

def up (b : ThetaIndex n m) : (n → ℤ) × (n → ℤ) := (fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ))

theorem pt_eq (b : ThetaIndex n m) : pt b = (m : ℝ)⁻¹ • lat (up b) := by
  ext <;> simp [pt, lat, up, div_eq_inv_mul]

theorem smul_pt (b : ThetaIndex n m) : ∃ l, (m : ℝ) • pt b = lat l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, lat_zero]⟩
  · exact ⟨up b, by rw [pt_eq, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem rat_pt (b : ThetaIndex n m) : IsRat (pt b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by rw [pt_eq]; simp [h, lat_zero]⟩
  · exact (smul_pt b).elim fun l hl => ⟨m, l, h, hl⟩

theorem red [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : ThetaIndex n m, ∀ c, ∃ l', up c + l = up (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_shift [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : ThetaIndex n m, φ (up c + l) = ∑ c : ThetaIndex n m, φ (up c) := by
  obtain ⟨r, hr⟩ := red (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : ThetaIndex n m => φ (up c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem alg_sym {a b : V n} (ha : IsRat a) (hb : IsRat b) (k : ℤ) :
    IsAlgebraic ℚ (ex (k * sym a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := sym_lat l l'
  rw [← h₂, ← h₄, sym_smul_left, sym_smul_right] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * sym a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have j0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert ex_alg (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem orth [NeZero m] {c : ThetaIndex n m} (hc : c ≠ 0) :
    ∑ b : ThetaIndex n m, ex (-2 * sym (pt b) (lat (up c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      sym (lat l) (lat (up c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by rw [sym_lat]; simp [up]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by rw [sym_lat]; simp [up]⟩
  have k := sum_shift (m := m) (fun l => ex (-2 * sym ((m : ℝ)⁻¹ • lat l) (lat (up c))))
    (fun l l' => ex_congr (-(l'.1 ⬝ᵥ (up c).2 - l'.2 ⬝ᵥ (up c).1)) (by
      rw [lat_add, lat_smul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0, sym_add_left, sym_lat]
      push_cast
      ring)) l
  simp only [lat_add, smul_add, sym_add_left, ofReal_add, mul_add, ex_add, ← Finset.sum_mul,
    ← pt_eq] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [sym_smul_left, x₁, ex, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def S (l : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) : V n → ℂ :=
  ex (l.1 ⬝ᵥ l.2 : ℤ) • tr 1 (lat l) F

theorem tr_S (l l' : (n → ℤ) × (n → ℤ)) (F : V n → ℂ) :
    tr 1 (lat l) (S l' F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • S (l' + l) F := by
  rw [S, S, tr_smul, tr_tr, smul_smul, smul_smul, ← ex_add, ← ex_add, lat_add, add_comm (lat l),
    sym_lat]
  congr 1
  refine ex_congr (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem S_per (hm : Even m) (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : S (l + (m : ℤ) • l') F = S l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [S, ← hl l', tr_tr, smul_smul, ← ex_add]
  rw [S, lat_add, lat_smul, Int.cast_natCast, sym_smul_left, sym_lat]
  congr 1
  refine ex_congr (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def P (b : ThetaIndex n m) (F : V n → ℂ) : V n → ℂ :=
  ∑ c : ThetaIndex n m, ex (-2 * sym (pt b) (lat (up c))) • S (up c) F

theorem sum_P [NeZero m] : ∑ b : ThetaIndex n m, P b F = (Fintype.card (ThetaIndex n m) : ℂ) • F := by
  simp only [P]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, orth hc, zero_smul]) (by simp)]
  have : up (0 : ThetaIndex n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, S, lat_zero, tr_zero, sym, ex_zero]

theorem P_eq [NeZero m] (h : InSiegelHalfSpace₂ Ω) (hm : Even m) (hF : Hol Ω 1 F)
    (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F) (b : ThetaIndex n m) :
    ∃ c : ℂ, P b F = c • tr 1 (pt b) (ThetaSeriesValue Ω) := by
  have h₁ : Hol Ω 1 (P b F) := Finset.sum_induction _ _ (fun _ _ => Hol.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.tr h _).smul _).smul _
  obtain ⟨u, hu⟩ := smul_pt b
  have h₂ : ∀ l, tr 1 (lat l) (P b F) = ex (l.1 ⬝ᵥ l.2 : ℤ) • ex (2 * sym (pt b) (lat l)) • P b F := by
    intro l
    rw [P, tr_sum, ← sum_shift (fun c => ex (-2 * sym (pt b) (lat c)) • S c F) (fun c c' => by
      rw [S_per hm hl]
      congr 1
      refine ex_congr (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [lat_add, lat_smul, sym_add_right, sym_smul_right, ← sym_smul_left, Int.cast_natCast, hu,
        sym_lat]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [tr_smul, tr_S, smul_comm, smul_smul (ex (2 * _)), ← ex_add, lat_add, sym_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.unique (h₁.tr h (-pt b)) fun l => by
    have e := congrArg (tr 1 (-pt b)) (h₂ l)
    rw [tr_tr, tr_smul, tr_smul, ex_int, smul_comm, ← inv_smul_eq_iff₀ (ex_ne _)] at e
    rw [← e, tr_tr, add_comm, smul_smul, sym_swap (lat l), sym_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (ex_ne _), ← ex_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← tr_smul, ← hc, tr_tr, sym_neg_left, sym_self, add_neg_cancel, tr_zero]
  simp [ex_zero]

end ThetaTorsionValues

open ThetaTorsionValues

theorem InSiegelHalfSpace₂.span (h : InSiegelHalfSpace₂ Ω) (hm : Even m) (h0 : m ≠ 0) (hF : Hol Ω 1 F)
    (hl : ∀ l, tr 1 ((m : ℝ) • lat l) F = F) :
    ∃ c : ThetaIndex n m → ℂ, F = ∑ b, c b • tr 1 (pt b) (ThetaSeriesValue Ω) := by
  have := NeZero.mk h0
  choose c hc using P_eq h hm hF hl
  have k : (Fintype.card (ThetaIndex n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (ThetaIndex n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_P, inv_smul_smul₀ k]

omit [DecidableEq n] in
theorem AlgFn.vec (ha : AlgFn (ThetaSeriesValue Ω)) : ∃ c : ℂ, ∀ (m : ℕ) a, IsRat a → ∀ b,
    ∃ x : ℂ, IsAlgebraic ℚ x ∧ vec m Ω a b = c * x := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨c, fun m a r b => ?_⟩
  have r₁ : IsRat ((m : ℝ) • a) := by simpa using rat_smul r m
  obtain ⟨x, x₁, x₂⟩ := hc _ (rat_add r₁ (rat_pt b))
  refine ⟨_, (alg_sym (rat_pt b) r₁ 1).mul x₁, ?_⟩
  rw [K.vec, tr, x₂, mul_left_comm]
  simp

end AnalyticThetaSeries.K
