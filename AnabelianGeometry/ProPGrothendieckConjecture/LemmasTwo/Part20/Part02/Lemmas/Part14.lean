import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part13

/-!
Deep open subgroups of a marked pro-`p` surface group have non-commutative quotients that kill the cusps. Two elements `x`, `y` of a finite `p`-group,
with `x`, `y` and `y * x` of order `p ^ 2`, fail to commute up to any given power. They give the images of the generators directly in genus at least two,
as three cusps in genus zero, and through the wreath product with `ℤ/p` in genus one.
-/

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp rel)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
/-- No two powers of `u` and `w` with exponents up to `k` commute. -/
def NotCommuteUpTo {P : Type} [Group P] (k : ℕ) (u w : P) : Prop :=
  ∀ i j, 0 < i → i ≤ k → 0 < j → j ≤ k → u ^ i * w ^ j * (u ^ i)⁻¹ * (w ^ j)⁻¹ ≠ 1

/-- The extension of `ℤ/q` by the Heisenberg group of its permutation module over `ℤ/m`, for the form `∑ v i * w (i + 2)`. -/
@[ext] structure CyclicHeisenberg (q m : ℕ) where
  v : ZMod q → ZMod m
  z : ZMod m
  s : ZMod q
namespace CyclicHeisenberg
variable {q m : ℕ}
section
variable [NeZero q]
def form (v w : ZMod q → ZMod m) : ZMod m := v ⬝ᵥ fun i => w (i + 2)
def shift (s : ZMod q) (v : ZMod q → ZMod m) : ZMod q → ZMod m := fun i => v (i - s)
theorem form_shift (s : ZMod q) (v w : ZMod q → ZMod m) : form (shift s v) (shift s w) = form v w :=
  Fintype.sum_equiv (Equiv.subRight s) _ _ fun i => by simp [shift, sub_add_eq_add_sub]
theorem form_add (v w w' : ZMod q → ZMod m) : form v (w + w') = form v w + form v w' := dotProduct_add ..
theorem add_form (v v' w : ZMod q → ZMod m) : form (v + v') w = form v w + form v' w := add_dotProduct ..
theorem form_sub (v w w' : ZMod q → ZMod m) : form v (w - w') = form v w - form v w' := dotProduct_sub ..
theorem sub_form (v v' w : ZMod q → ZMod m) : form (v - v') w = form v w - form v' w := sub_dotProduct ..
theorem smul_form (i : ℕ) (v w : ZMod q → ZMod m) : form (i • v) w = i • form v w := smul_dotProduct ..
theorem form_smul (i : ℕ) (v w : ZMod q → ZMod m) : form v (i • w) = i • form v w := dotProduct_smul ..
theorem form_neg (v w : ZMod q → ZMod m) : form (-v) w = -form v w := neg_dotProduct ..
end
theorem shift_add (s : ZMod q) (v w : ZMod q → ZMod m) : shift s (v + w) = shift s v + shift s w := rfl
theorem shift_sub (s : ZMod q) (v w : ZMod q → ZMod m) : shift s (v - w) = shift s v - shift s w := rfl
theorem shift_neg (s : ZMod q) (v : ZMod q → ZMod m) : shift s (-v) = -shift s v := rfl
theorem shift_shift (s t : ZMod q) (v : ZMod q → ZMod m) : shift s (shift t v) = shift (s + t) v := by
  ext i; simp [shift, sub_sub]
theorem shift_zero (v : ZMod q → ZMod m) : shift 0 v = v := by ext i; simp [shift]
variable [NeZero q]
instance : Mul (CyclicHeisenberg q m) := ⟨fun a b => ⟨a.v + shift a.s b.v, a.z + b.z + form a.v (shift a.s b.v), a.s + b.s⟩⟩
instance : One (CyclicHeisenberg q m) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (CyclicHeisenberg q m) := ⟨fun a => ⟨-shift (-a.s) a.v, -a.z + form a.v a.v, -a.s⟩⟩
theorem mul_d (a b : CyclicHeisenberg q m) : a * b = ⟨a.v + shift a.s b.v, a.z + b.z + form a.v (shift a.s b.v), a.s + b.s⟩ := rfl
omit [NeZero q] in
theorem one_d : (1 : CyclicHeisenberg q m) = ⟨0, 0, 0⟩ := rfl
theorem inv_d (a : CyclicHeisenberg q m) : a⁻¹ = ⟨-shift (-a.s) a.v, -a.z + form a.v a.v, -a.s⟩ := rfl
instance : Group (CyclicHeisenberg q m) := Group.ofLeftAxioms
  (fun a b c => by
    simp only [mul_d, CyclicHeisenberg.mk.injEq, shift_add, shift_shift, form_add, add_form, add_assoc, true_and, and_true]
    rw [← shift_shift a.s, form_shift]; ring)
  (fun a => by simp only [mul_d, one_d, shift_zero]; ext <;> simp [form])
  (fun a => by simp only [mul_d, one_d, inv_d, form_neg, form_shift]; ext <;> simp)
def equiv : CyclicHeisenberg q m ≃ (ZMod q → ZMod m) × ZMod m × ZMod q := ⟨fun a => (a.v, a.z, a.s), fun a => ⟨a.1, a.2.1, a.2.2⟩, fun _ => rfl, fun _ => rfl⟩
instance [NeZero m] : Finite (CyclicHeisenberg q m) := .of_equiv _ equiv.symm
theorem card : Nat.card (CyclicHeisenberg q m) = m ^ q * (m * q) := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_prod, Nat.card_fun]; simp
theorem pow_v (a : CyclicHeisenberg q m) (h : a.s = 0) (i : ℕ) : (a ^ i).v = i • a.v ∧ (a ^ i).s = 0 := by
  induction i with
  | zero => simp [one_d]
  | succ i ih => exact ⟨by rw [pow_succ, mul_d, succ_nsmul, ← ih.1]; simp [ih, shift_zero], by rw [pow_succ, mul_d]; simp [ih, h]⟩
def turn (s : ZMod q) : CyclicHeisenberg q m := ⟨0, 0, s⟩
theorem turn_pow (s : ZMod q) (i : ℕ) : (turn s : CyclicHeisenberg q m) ^ i = turn (i • s) := by
  induction i with
  | zero => simp [turn, one_d]
  | succ i ih => rw [pow_succ, ih, mul_d, succ_nsmul]; ext <;> simp [turn, form, shift]
theorem orderOf_turn (s : ZMod q) : orderOf (turn s : CyclicHeisenberg q m) = addOrderOf s := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) (addOrderOf_dvd_of_nsmul_eq_zero ?_)
  · rw [turn_pow, addOrderOf_nsmul_eq_zero]; rfl
  · have := congrArg CyclicHeisenberg.s (pow_orderOf_eq_one (turn s : CyclicHeisenberg q m))
    rwa [turn_pow] at this
omit [NeZero q] in
theorem shift_single (s i : ZMod q) : shift s (Pi.single i 1 : ZMod q → ZMod m) = Pi.single (i + s) 1 := by
  ext j; simp [shift, Pi.single_apply, sub_eq_iff_eq_add]
theorem single_form (i : ZMod q) (w : ZMod q → ZMod m) : form (Pi.single i 1) w = w (i + 2) := by simp [form]
end CyclicHeisenberg
theorem orderOf_eq_of_mul_eq {P : Type} [Group P] {a b c : P} (h : c * a = b * c) : orderOf a = orderOf b :=
  SemiconjBy.orderOf_eq c h
open CyclicHeisenberg in
/-- There are finite `p`-groups generated by `x` and `y`, with `x`, `y` and `y * x` of order `p ^ 2`, in which elements fail to commute up to any given power. -/
theorem exists_triangle_group {p : ℕ} [hp : Fact p.Prime] (h2 : p ≠ 2) (k : ℕ) : ∃ (P : Type) (_ : Group P) (x y : P), Finite P ∧ IsPGroup p P ∧ orderOf x = p ^ 2 ∧ orderOf y = p ^ 2 ∧
    orderOf (y * x) = p ^ 2 ∧ ∃ u ∈ Subgroup.closure {x, y}, ∃ w ∈ Subgroup.closure {x, y}, NotCommuteUpTo k u w := by
  have p3 : 3 ≤ p := lt_of_le_of_ne hp.1.two_le h2.symm
  have q9 : 9 ≤ p ^ 2 := by nlinarith
  have : NeZero (p ^ 2) := ⟨by omega⟩
  have : NeZero (p ^ (k * k)) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
  have ne (i : ℕ) (h : 0 < i) (h' : i < 9) : (i : ZMod (p ^ 2)) ≠ 0 := fun e => by
    have := Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).1 e); omega
  have n2 := ne 2 (by simp) (by simp)
  have n3 := ne 3 (by simp) (by simp)
  have n4 := ne 4 (by simp) (by simp)
  have n6 := ne 6 (by simp) (by simp)
  have n8 := ne 8 (by simp) (by simp)
  push_cast at n2 n3 n4 n6 n8
  have t3 : (1 : ZMod (p ^ 2)) + 2 ≠ 0 := by convert n3; norm_num
  have two : (1 : ZMod (p ^ 2)) + 1 = 2 := by norm_num
  have : Fact (1 < p ^ 2) := ⟨by omega⟩
  let e (i : ZMod (p ^ 2)) : ZMod (p ^ 2) → ZMod (p ^ (k * k)) := Pi.single i 1
  let y : CyclicHeisenberg (p ^ 2) (p ^ (k * k)) := turn 1
  let x : CyclicHeisenberg (p ^ 2) (p ^ (k * k)) := ⟨e 2 - e 0, -1, 1⟩
  have oy : orderOf y = p ^ 2 := by rw [orderOf_turn, ZMod.addOrderOf_one]
  have y2 : y ^ 2 = turn 2 := by simp [y, turn_pow]
  have y4 : y ^ 4 = turn 4 := by simp [y, turn_pow]
  have sz (s : ZMod (p ^ 2)) : shift s (0 : ZMod (p ^ 2) → ZMod (p ^ (k * k))) = 0 := rfl
  have zf (w : ZMod (p ^ 2) → ZMod (p ^ (k * k))) : form 0 w = 0 := zero_dotProduct _
  have fz (w : ZMod (p ^ 2) → ZMod (p ^ (k * k))) : form w 0 = 0 := dotProduct_zero _
  refine ⟨_, _, x, y, inferInstance, .of_card (n := k * k * p ^ 2 + (k * k + 2)) (by rw [card]; ring), ?_, oy, ?_, x * y⁻¹, ?_, y ^ 4 * (x * y⁻¹) * (y ^ 4)⁻¹, ?_, fun i j i0 i1 j0 j1 h => ?_⟩
  · refine (orderOf_eq_of_mul_eq (c := ⟨e 0 + e 1, 0, 0⟩) ?_).trans oy
    simp only [x, y, e, turn, mul_d, shift_zero, shift_add, shift_single, add_form, single_form, CyclicHeisenberg.mk.injEq]
    exact ⟨by simp only [zero_add, two]; abel, by simp [zf, n2, t3], by simp⟩
  · have : orderOf (y ^ 2) = p ^ 2 := by
      rw [Nat.Coprime.orderOf_pow, oy]
      rw [oy]; exact ((Nat.coprime_primes hp.1 Nat.prime_two).2 h2).pow_left 2
    refine (orderOf_eq_of_mul_eq (c := ⟨e 1, 0, 0⟩) ?_).trans this
    rw [y2]
    simp only [x, y, e, turn, mul_d, shift_zero, shift_sub, shift_single, single_form, CyclicHeisenberg.mk.injEq]
    exact ⟨by simp only [zero_add, add_comm (2 : ZMod _)]; abel, by simp [zf, add_comm, n2], by simp [two]⟩
  · exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  · have hy : y ∈ Subgroup.closure {x, y} := Subgroup.subset_closure (by simp)
    exact mul_mem (mul_mem (pow_mem hy 4) (mul_mem (Subgroup.subset_closure (by simp)) (inv_mem hy))) (inv_mem (pow_mem hy 4))
  · have hu : x * y⁻¹ = ⟨e 2 - e 0, -1, 0⟩ := by
      rw [mul_inv_eq_iff_eq_mul]
      simp [x, y, turn, mul_d, sz, fz]
    have hw : y ^ 4 * (x * y⁻¹) * (y ^ 4)⁻¹ = ⟨e 6 - e 4, -1, 0⟩ := by
      rw [mul_inv_eq_iff_eq_mul, hu, y4]
      simp only [turn, mul_d, shift_sub, shift_single, zf, sz, fz, e, CyclicHeisenberg.mk.injEq]
      exact ⟨by norm_num, by ring, by ring⟩
    rw [hw, hu, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
    have c46 : (4 : ZMod (p ^ 2)) ≠ 6 := fun h => n2 (by linear_combination -h)
    have c26 : (2 : ZMod (p ^ 2)) ≠ 6 := fun h => n4 (by linear_combination -h)
    have c24 : (2 : ZMod (p ^ 2)) ≠ 4 := fun h => n2 (by linear_combination -h)
    have c82 : (8 : ZMod (p ^ 2)) ≠ 2 := fun h => n6 (by linear_combination h)
    have c62 : (6 : ZMod (p ^ 2)) ≠ 2 := fun h => n4 (by linear_combination h)
    have f1 : form (e 2 - e 0) (e 6 - e 4) = -1 := by
      rw [sub_form, single_form, single_form, show (2 : ZMod (p ^ 2)) + 2 = 4 by norm_num, zero_add]
      simp [e, c46, c26, c24]
    have f2 : form (e 6 - e 4) (e 2 - e 0) = 0 := by
      rw [sub_form, single_form, single_form, show (6 : ZMod (p ^ 2)) + 2 = 8 by norm_num, show (4 : ZMod (p ^ 2)) + 2 = 6 by norm_num]
      simp [e, c82, c62, n6, n8]
    have h := congrArg CyclicHeisenberg.z h
    simp only [mul_d, (pow_v (⟨e 2 - e 0, -1, 0⟩ : CyclicHeisenberg (p ^ 2) (p ^ (k * k))) rfl i), (pow_v (⟨e 6 - e 4, -1, 0⟩ : CyclicHeisenberg (p ^ 2) (p ^ (k * k))) rfl j),
      shift_zero, smul_form, form_smul, f1, f2, smul_zero, add_zero] at h
    rw [add_comm, add_comm (CyclicHeisenberg.z _), add_eq_right, smul_neg, smul_neg, neg_eq_zero, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    have l1 : i * j ≤ k * k := Nat.mul_le_mul i1 j1
    have l2 : k * k < p ^ (k * k) := Nat.lt_pow_self hp.1.one_lt
    have := Nat.le_of_dvd (Nat.mul_pos j0 i0) h
    rw [mul_comm j i] at this
    omega

theorem notCommuteUpTo_exists_of_closure {R P : Type} [Group R] [Group P] {t : R →* P} {k : ℕ} {x y u w : P} (hu : u ∈ Subgroup.closure {x, y}) (hw : w ∈ Subgroup.closure {x, y})
    (nc : NotCommuteUpTo k u w) (hx : x ∈ t.range) (hy : y ∈ t.range) : ∃ u w, NotCommuteUpTo k (t u) (t w) := by
  have le : Subgroup.closure {x, y} ≤ t.range := (Subgroup.closure_le _).2 (by rintro _ (rfl | rfl) <;> assumption)
  obtain ⟨u, rfl⟩ := le hu
  obtain ⟨w, rfl⟩ := le hw
  exact ⟨u, w, nc⟩
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] (x z : P)
def step (i : Multiplicative (ZMod p)) : P := if i.toAdd = 0 then 1 else if i.toAdd = 1 then x else z * x
theorem wreath_pow (f : Multiplicative (ZMod p) → P) (e : ℕ) : (⟨f, 1⟩ : P ≀ᵣ Multiplicative (ZMod p)) ^ e = ⟨f ^ e, 1⟩ := by
  induction e with
  | zero => simp only [pow_zero]; rfl
  | succ e ih => rw [pow_succ, ih, RegularWreathProduct.mul_def]; simp [pow_succ]
/-- In the wreath product with `ℤ/p` the commutator of `step x z` with the shift has the coordinates `x`, `z`, `(z * x)⁻¹` and `1`. -/
theorem wreath_commutator (h2 : p ≠ 2) {q : ℕ} (ox : orderOf x = q) (oz : orderOf z = q) (oo : orderOf (z * x) = q) :
    let a : P ≀ᵣ Multiplicative (ZMod p) := ⟨step x z, 1⟩
    let b : P ≀ᵣ Multiplicative (ZMod p) := ⟨1, .ofAdd 1⟩
    orderOf (a * b * a⁻¹ * b⁻¹) = q := by
  intro a b
  have n2 : (2 : ZMod p) ≠ 0 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)))
  have e : a * b * a⁻¹ * b⁻¹ = ⟨fun i => step x z i * (step x z (.ofAdd (i.toAdd - 1)))⁻¹, 1⟩ := by
    ext i
    · simp [a, b, mul_comm, div_eq_mul_inv]
    · simp [a, b]
  rw [e]
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ?_) ?_
  · rw [wreath_pow]
    congr 1
    funext i
    rw [Pi.pow_apply]
    by_cases i0 : i.toAdd = 0
    · have : (-1 : ZMod p) ≠ 1 := fun h => n2 (by linear_combination -h)
      simp [step, i0, this]
      rw [← mul_inv_rev, inv_pow, ← oo, pow_orderOf_eq_one, inv_one]
    by_cases i1 : i.toAdd = 1
    · simp [step, i1, ← ox, pow_orderOf_eq_one]
    by_cases i2 : i.toAdd = 2
    · have : (2 : ZMod p) ≠ 1 := fun h => one_ne_zero (α := ZMod p) (by linear_combination h)
      simp [step, i2, n2, this, show (2 : ZMod p) - 1 = 1 by norm_num, ← oz, pow_orderOf_eq_one]
    · simp [step, i0, i1, sub_eq_zero, show i.toAdd - 1 ≠ 1 from fun h => i2 (by linear_combination h)]
  · have := pow_orderOf_eq_one (⟨fun i => step x z i * (step x z (.ofAdd (i.toAdd - 1)))⁻¹, 1⟩ : P ≀ᵣ Multiplicative (ZMod p))
    rw [wreath_pow] at this
    have := congrFun (congrArg RegularWreathProduct.left this) (.ofAdd 1)
    rw [← ox]
    exact orderOf_dvd_of_pow_eq_one (by simpa [step] using this)
end
variable {R : Type} [Group R]
theorem notCommuteUpTo_of_wreath {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {P : Type} [Group P] {x z u w : P} {k : ℕ} (hu : u ∈ Subgroup.closure {x, z}) (hw : w ∈ Subgroup.closure {x, z})
    (nc : NotCommuteUpTo k u w) (t : R →* P ≀ᵣ Multiplicative (ZMod p)) {a b : R} (ha : t a = ⟨step x z, 1⟩) (hb : t b = ⟨1, .ofAdd 1⟩) :
    ∃ u w, NotCommuteUpTo k (t u) (t w) := by
  let V : Subgroup R := (RegularWreathProduct.rightHom.comp t).ker
  have hV (r : V) : (t r).right = 1 := r.2
  let ev : V →* P := .mk' (fun r => (t r).left (.ofAdd 1)) fun r s => by simp [hV]
  have n2 : (1 : ZMod p) + 1 ≠ 0 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff 2 p).1 (by push_cast; linear_combination h)))
  have aV : a ∈ V := by simp [V, MonoidHom.mem_ker, ha]
  have cV : b⁻¹ * a * b ∈ V := by simp [V, MonoidHom.mem_ker, ha, hb]
  have ea : ev ⟨a, aV⟩ = x := by simp [ev, ha, step]
  have ec : ev ⟨_, cV⟩ = z * x := by simp [ev, ha, hb, step, n2]
  obtain ⟨u, w, nc⟩ := notCommuteUpTo_exists_of_closure hu hw nc ⟨_, ea⟩ ⟨⟨_, cV⟩ * ⟨a, aV⟩⁻¹, by rw [map_mul, map_inv, ea, ec, mul_inv_cancel_right]⟩
  refine ⟨u, w, fun i j i0 i1 j0 j1 h => nc i j i0 i1 j0 j1 ?_⟩
  rw [← map_pow, ← map_pow, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul] at h ⊢
  exact congrFun (congrArg RegularWreathProduct.left h) _
variable [TopologicalSpace R] [IsTopologicalGroup R]
/-- A homomorphism with open kernel sends the closed subgroup generated by `c` into the powers of the image of `c`. -/
theorem exists_zpow_of_mem_cyc {P : Type} [Group P] {f : R →* P} (lc : IsLocallyConstant f) {c z : R} (h : z ∈ Cyc c) : ∃ e : ℤ, f c ^ e = f z := by
  have cl : IsClosed (((Subgroup.zpowers (f c)).comap f : Subgroup R) : Set R) := ⟨lc (Subgroup.zpowers (f c) : Set P)ᶜ⟩
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show c ∈ (Subgroup.zpowers (f c)).comap f from Subgroup.mem_zpowers (f c))) cl h
/-- If `R` has finite quotients in which the cusps have orders that stay the same while elements fail to commute up to any given power, then deep open subgroups have non-commutative quotients that kill the cusps. -/
theorem levels_of_cusp_orders [CompactSpace R] {n : ℕ} (y : Fin n → R) (o : Fin n → ℕ)
    (h : ∀ k, ∃ (P : Type) (_ : Group P) (t : R →* P), IsLocallyConstant t ∧ (∀ j, orderOf (t (y j)) = o j) ∧ ∃ u w, NotCommuteUpTo k (t u) (t w)) :
    ∃ N : OpenSubgroup R, ∀ B ≤ N, ∃ M : OpenSubgroup R, (∀ z ∈ B, z ∈ Cusp y → z ∈ M) ∧ (∀ a ∈ B, ∀ z ∈ B, z ∈ M → a * z * a⁻¹ ∈ M) ∧
      ∃ a ∈ B, ∃ b ∈ B, a * b * a⁻¹ * b⁻¹ ∉ M := by
  obtain ⟨P, _, s, ls, os, -⟩ := h 0
  refine ⟨⟨s.ker, ls {1}⟩, fun B hB => ?_⟩
  have : Finite (R ⧸ B.toSubgroup) := B.toSubgroup.quotient_finite_of_isOpen B.isOpen'
  have fi : B.toSubgroup.index ≠ 0 := (Subgroup.finiteIndex_of_finite_quotient (H := B.toSubgroup)).index_ne_zero
  obtain ⟨Q, _, t, lt, ot, u, w, nc⟩ := h B.toSubgroup.index
  obtain ⟨i, i0, i1, mi⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi u
  obtain ⟨j, j0, j1, mj⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi w
  refine ⟨⟨t.ker, lt {1}⟩, ?_, fun a _ z _ hz => (inferInstance : t.ker.Normal).conj_mem z hz a, _, mi, _, mj, fun hm => nc i j i0 i1 j0 j1 ?_⟩
  · rintro z zB ⟨c, r, hz⟩
    obtain ⟨e, he⟩ := exists_zpow_of_mem_cyc (f := s.prod t) (ls.prodMk lt) hz
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 he
    have sz : s z = 1 := hB zB
    change s _ ^ e = s z at e1
    change t _ ^ e = t z at e2
    change t z = 1
    rw [sz, map_mul, map_mul, map_inv, conj_zpow, conj_eq_one_iff, ← orderOf_dvd_iff_zpow_eq_one, os, ← ot, orderOf_dvd_iff_zpow_eq_one] at e1
    rw [← e2, map_mul, map_mul, map_inv, conj_zpow, e1, mul_one, mul_inv_cancel]
  · have := MonoidHom.mem_ker.1 (show _ ∈ t.ker from hm)
    simpa using this
theorem markedGroup_levels : DPl := by
  intro p _ R _ _ _ _ _ _ g n a b y hp ⟨n1, gn, _, un⟩ _
  match g, n with
  | 0, n + 3 =>
    refine levels_of_cusp_orders y (Fin.cons (p ^ 2) (Fin.cons (p ^ 2) (Fin.cons (p ^ 2) fun _ => 1))) fun k => ?_
    obtain ⟨P, _, x, z, _, pP, ox, oz, oo, u, hu, w, hw, nc⟩ := exists_triangle_group hp k
    obtain ⟨t, ⟨lt, -, -, ty⟩, -⟩ := un P pP Fin.elim0 Fin.elim0 (Fin.cons z (Fin.cons x (Fin.cons (z * x)⁻¹ fun _ => 1))) (by simp [rel, List.ofFn_succ])
    refine ⟨P, _, t, lt, fun j => ?_, notCommuteUpTo_exists_of_closure hu hw nc ⟨y 1, ty 1⟩ ⟨y 0, ty 0⟩⟩
    rw [ty]
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => ?_)) j
    · exact oz
    · exact ox
    · exact (orderOf_inv _).trans oo
    · exact orderOf_one
  | 1, n + 1 =>
    refine levels_of_cusp_orders y (Fin.cons (p ^ 2) fun _ => 1) fun k => ?_
    obtain ⟨P, _, x, z, _, pP, ox, oz, oo, u, hu, w, hw, nc⟩ := exists_triangle_group hp k
    let α : P ≀ᵣ Multiplicative (ZMod p) := ⟨step x z, 1⟩
    let β : P ≀ᵣ Multiplicative (ZMod p) := ⟨1, .ofAdd 1⟩
    have pW : IsPGroup p (P ≀ᵣ Multiplicative (ZMod p)) := by
      obtain ⟨r, hr⟩ := IsPGroup.iff_card.1 pP
      exact .of_card (n := r * p + 1) (by rw [RegularWreathProduct.card, hr]; simp [pow_succ, pow_mul])
    obtain ⟨t, ⟨lt, ta, tb, ty⟩, -⟩ := un _ pW (fun _ => α) (fun _ => β) (Fin.cons (α * β * α⁻¹ * β⁻¹)⁻¹ fun _ => 1) (by simp [rel, List.ofFn_succ])
    refine ⟨_, _, t, lt, fun j => ?_, notCommuteUpTo_of_wreath hp hu hw nc t (ta 0) (tb 0)⟩
    rw [ty]
    refine Fin.cases ?_ (fun j => ?_) j
    · exact (orderOf_inv _).trans (wreath_commutator x z hp ox oz oo)
    · exact orderOf_one
  | g + 2, n =>
    refine levels_of_cusp_orders y (fun _ => 1) fun k => ?_
    obtain ⟨P, _, x, z, _, pP, -, -, -, u, hu, w, hw, nc⟩ := exists_triangle_group hp k
    obtain ⟨t, ⟨lt, ta, -, ty⟩, -⟩ := un P pP (Fin.cons x (Fin.cons z fun _ => 1)) (fun _ => 1) (fun _ => 1) (by simp [rel, List.ofFn_succ])
    exact ⟨P, _, t, lt, fun j => by rw [ty, orderOf_one], notCommuteUpTo_exists_of_closure hu hw nc ⟨a 0, ta 0⟩ ⟨a 1, ta 1⟩⟩
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 => omega
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
