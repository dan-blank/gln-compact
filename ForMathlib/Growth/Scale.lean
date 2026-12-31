import ForMathlib.Compatibility02.Lemmas

theorem Nat.pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem Nat.sq_le_two_pow_succ (n : ℕ) : n ^ 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : n < 2 ^ n := n.lt_two_pow_self
    grind

theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))

structure GrowthScale where
  dim : ℕ → ℕ
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)

namespace GrowthScale

instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩

def Absorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ s → f x ≤ σ.dim (s + 1)

def DimAbsorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ.dim s → f x ≤ σ.dim (s + 1)

variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}

theorem dim_mono (σ : GrowthScale) : Monotone σ.dim :=
  monotone_nat_of_le_succ fun s => by linarith [σ.two_mul_dim_le s]

theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)

theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)

theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)

theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)

theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)

theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone

theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (Nat.mul_le_mul_left 2 ih).trans (σ.two_mul_dim_le (s + k))

theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s

theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))

theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))

theorem le_dim_add_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) : a ≤ σ.dim (s + k) :=
  le_dim_of_le_two_pow ha (by omega)

theorem le_two_pow_of_le (ha : a ≤ σ s) : a ≤ 2 ^ σ s := ha.trans Nat.lt_two_pow_self.le

theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)

theorem le_dim_of_level_le (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ.dim t :=
  ha.trans (σ.dim_mono hst)

theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst

theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]

theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)

theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)

theorem sum_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∑ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.sum_le_card_nsmul I u _ hu).trans (mul_le hI le_rfl)

theorem prod_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ.dim s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∏ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.prod_le_pow_card I u _ hu).trans (pow_le_size_succ_of_le_dim le_rfl hI)

theorem add_le_dim (ha : a ≤ σ.dim s) (hb : b ≤ σ.dim s) : a + b ≤ σ.dim (s + 1) := by
  linarith [σ.two_mul_dim_le s]

theorem le_two_pow_of_le_two_pow (ha : a ≤ 2 ^ σ s) (hst : s ≤ t) : a ≤ 2 ^ σ t :=
  ha.trans (Nat.pow_le_pow_right two_pos (σ.mono hst))

theorem mul_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a * b ≤ 2 ^ σ (s + 1) :=
  calc a * b ≤ 2 ^ (σ s + σ s) := pow_add 2 _ _ ▸ Nat.mul_le_mul ha hb
    _ ≤ 2 ^ σ (s + 1) := Nat.pow_le_pow_right two_pos (add_le le_rfl le_rfl)

theorem add_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ 2 ^ σ s) : a + b ≤ 2 ^ σ (s + 1) :=
  calc a + b ≤ 2 * 2 ^ σ s := by omega
    _ ≤ 2 ^ σ (s + 1) := mul_le_two_pow (le_two_pow_of_le (σ.two_le s)) le_rfl

theorem pow_le_two_pow (ha : a ≤ 2 ^ σ s) (hb : b ≤ σ s) : a ^ b ≤ 2 ^ σ (s + 1) :=
  calc a ^ b ≤ 2 ^ (σ s * b) := pow_mul 2 _ _ ▸ Nat.pow_le_pow_left ha b
    _ ≤ 2 ^ σ (s + 1) := Nat.pow_le_pow_right two_pos (mul_le le_rfl hb)

theorem factorial_le_two_pow (ha : a ≤ σ s) : a.factorial ≤ 2 ^ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_two_pow (le_two_pow_of_le ha) ha)

section Real

variable {x y : ℝ}

theorem cast_le (ha : a ≤ σ s) : (a : ℝ) ≤ σ s := Nat.cast_le.2 ha

theorem ofNat_le [a.AtLeastTwo] (ha : a ≤ σ s) : (ofNat(a) : ℝ) ≤ σ s := cast_le ha

theorem one_le_cast (σ : GrowthScale) (s : ℕ) : (1 : ℝ) ≤ σ s :=
  Nat.one_le_cast.2 (σ.one_le s)

theorem le_cast_size_of_level_le (hx : x ≤ σ s) (hst : s ≤ t) : x ≤ σ t :=
  hx.trans (cast_le (σ.mono hst))

theorem add_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) : x + y ≤ σ (s + 1) :=
  (add_le_add hx hy).trans (mod_cast add_le le_rfl le_rfl)

theorem mul_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) (nonneg : 0 ≤ y) : x * y ≤ σ (s + 1) :=
  (mul_le_mul hx hy nonneg (Nat.cast_nonneg _)).trans (mod_cast σ.mul_self_le s)

theorem pow_le_cast (hx : x ≤ σ s) (hb : b ≤ σ.dim s) (nonneg : 0 ≤ x) : x ^ b ≤ σ (s + 1) :=
  (pow_le_pow_left₀ nonneg hx b).trans (mod_cast pow_le_size_succ_of_le_dim le_rfl hb)

theorem log_natCast_le (ha : a ≤ 2 ^ σ s) : Real.log a ≤ σ s := by
  rcases a.eq_zero_or_pos with rfl | pos
  · simp
  calc Real.log a ≤ Real.log (2 ^ σ s) := Real.log_le_log (mod_cast pos) (mod_cast ha)
    _ = σ s * Real.log 2 := Real.log_pow _ _
    _ ≤ σ s := mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])

end Real

theorem Absorbs.mono (hσ : σ.Absorbs g) (hfg : f ≤ g) : σ.Absorbs f :=
  fun s x hx => (hfg x).trans (hσ s x hx)

theorem Absorbs.le_dim_succ_of_le_size (hσ : σ.Absorbs id) (ha : a ≤ σ s) : a ≤ σ.dim (s + 1) :=
  hσ s a ha

theorem DimAbsorbs.mul_le_dim_add_two (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a * b ≤ σ.dim (s + 2) :=
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ σ.dim (s + 2) := hσ (s + 1) _ (add_le_dim ha hb)

theorem DimAbsorbs.pow_le_dim_add_three (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a ^ b ≤ σ.dim (s + 3) :=
  (a.pow_le_two_pow_mul b).trans (hσ _ _ (hσ.mul_le_dim_add_two ha hb))

def ofDim (d : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ d s)
    (double : ∀ s : ℕ, 2 * d s ≤ d (s + 1)) (B : ℕ) (le : d 0 ≤ B) : GrowthScale where
  dim := d
  size s := B ^ d s ^ s
  two_le_dim := two_le
  dim_le_size
    | 0 => by simpa using le
    | s + 1 => (Nat.le_self_pow s.succ_ne_zero _).trans (Nat.lt_pow_self ((two_le 0).trans le)).le
  two_mul_dim_le := double
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_succ]
    gcongr <;> linarith [two_le 0, double s]

def slowest (n X : ℕ) : GrowthScale :=
  ofDim (fun s : ℕ => (n + 2) * 2 ^ s) (fun s => by nlinarith [Nat.one_le_two_pow (n := s)])
    (fun s => le_of_eq (by ring)) (X + n + 2) (by simp)

theorem le_slowest (n X s : ℕ) : X ≤ slowest n X s :=
  le_size_of_level_le (s := 0) (by simp [slowest, ofDim, add_assoc]) s.zero_le

end GrowthScale
