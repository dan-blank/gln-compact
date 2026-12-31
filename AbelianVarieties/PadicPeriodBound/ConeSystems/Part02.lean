import AbelianVarieties.PadicPeriodBound.ConeSystems.Part01

open Fintype Finset Matrix
noncomputable section
namespace PeriodBoundConeSystems.EG
open Classical HeightLimitLattices PeriodBoundGradedLattices.Ar
variable {Ω : Type} [Fintype Ω] {N q I : ℕ} [NeZero N] [NeZero q]

def dig (q n : ℕ) (x : ZMod N) : ZMod q := (x.val / q ^ n : ℕ)
omit [NeZero N] in
theorem low_iff (m) (x y : ZMod N) : x.val % q ^ m = y.val % q ^ m ↔ ∀ n < m, dig q n x = dig q n y := by
  simpa [dig, ZMod.natCast_eq_natCast_iff', Nat.mod_one] using gradedLattices_lemma1 one_pos (NeZero.pos q) x.val y.val m
theorem hi_iff (hN : N = q ^ I) {m} (hm : m ≤ I) (x y : ZMod N) :
    x.val / q ^ m = y.val / q ^ m ↔ ∀ n : Fin I, m ≤ n.1 → dig q n x = dig q n y := by
  have lt : ∀ x : ZMod N, x.val / q ^ m % (1 * q ^ (I - m)) = x.val / q ^ m := fun x => Nat.mod_eq_of_lt (by
    rw [one_mul, Nat.div_lt_iff_lt_mul (pow_pos (NeZero.pos q) _), ← pow_add, Nat.sub_add_cancel hm, ← hN]; exact x.val_lt)
  have := gradedLattices_lemma1 one_pos (NeZero.pos q) (x.val / q ^ m) (y.val / q ^ m) (I - m)
  rw [lt, lt] at this
  simp only [this, Nat.mod_one, true_and, Nat.div_one, Nat.div_div_eq_div_mul, ← pow_add, dig, ZMod.natCast_eq_natCast_iff']
  refine ⟨fun h n l => ?_, fun h i l => h ⟨m + i, by omega⟩ (by simp)⟩
  have := h (n - m) (by omega)
  rwa [Nat.add_sub_cancel' l] at this
theorem dig_add (hN : N = q ^ I) (hq : q ∣ N) {n} (hn : n < I) (x w : ZMod N) :
    dig q n (x + ((q ^ n : ℕ) : ZMod N) * w) = dig q n x + ZMod.castHom hq (ZMod q) w := by
  have e : x + (q ^ n : ℕ) * w = ((x.val + q ^ n * w.val : ℕ) : ZMod N) := by simp
  have hN' : N = q ^ n * (q * q ^ (I - n - 1)) := by rw [hN, ← pow_succ', ← pow_add]; congr 1; omega
  rw [e, dig, ZMod.val_natCast]
  generalize hy : x.val + q ^ n * w.val = y
  have : y % N / q ^ n = y / q ^ n % (q * q ^ (I - n - 1)) := by rw [hN', Nat.mod_mul_right_div_self]
  rw [this, (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mul_right_mod _ _ _), ← hy,
    Nat.add_mul_div_left _ _ (pow_pos (NeZero.pos q) _), Nat.cast_add, dig, ZMod.castHom_apply, ZMod.natCast_val]
variable {R : Type} [Fintype R]
def FlZ (q : ℕ) (Z : Ω → R → ZMod N) (m : ℕ) : Setoid Ω := Setoid.ker fun ω r => (Z ω r).val % q ^ m
omit [Fintype Ω] [Fintype R] [NeZero q] in
theorem FlZ_iff (hN : N = q ^ I) {m} (hm : m ≤ I) (Z : Ω → R → ZMod N) (a b) :
    FlZ q Z m a b ↔ ∀ r, ((q ^ m : ℕ) : ZMod N) ∣ Z a r - Z b r :=
  funext_iff.trans (forall_congr' fun _ => mod_iff (hN ▸ pow_dvd_pow _ hm) _ _)
omit [Fintype Ω] in
theorem coneSystems_lemma7 (hN : N = q ^ I) (hq : q ∣ N) (n : Fin I) {Z : Ω → R → ZMod N} {a b} (h : FlZ q Z n a b) (f : R → ZMod N) :
    dig q n (f ⬝ᵥ Z a) = dig q n (f ⬝ᵥ Z b) ↔
      (ZMod.castHom hq (ZMod q) ∘ f) ⬝ᵥ (fun r => dig q n (Z a r)) = (ZMod.castHom hq (ZMod q) ∘ f) ⬝ᵥ fun r => dig q n (Z b r) := by
  choose w hw using (FlZ_iff hN n.2.le Z a b).1 h
  have e : ∀ r, Z a r = Z b r + (q ^ n.1 : ℕ) * w r := fun r => by rw [← hw]; ring
  have e' : f ⬝ᵥ Z a = f ⬝ᵥ Z b + (q ^ n.1 : ℕ) * (f ⬝ᵥ w) := by
    simp only [dotProduct, e, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e', dig_add hN hq n.2]
  simp only [e, dig_add hN hq n.2, dotProduct, mul_add, sum_add_distrib, add_eq_left, map_sum, map_mul, Function.comp]
omit [Fintype Ω] [NeZero q] in
theorem FlZ_lin [DecidableEq R] (hN : N = q ^ I) {m} (hm : m ≤ I) (Z : Ω → R → ZMod N) {u : Matrix R R (ZMod N)} (hu : IsUnit u) (a b) :
    FlZ q (fun ω => u *ᵥ Z ω) m a b ↔ FlZ q Z m a b := by
  have k : ∀ (Z : Ω → R → ZMod N) (u : Matrix R R (ZMod N)), FlZ q Z m a b → FlZ q (fun ω => u *ᵥ Z ω) m a b := fun Z u h =>
    (FlZ_iff hN hm _ _ _).2 fun r => by
      rw [← Pi.sub_apply, ← mulVec_sub]
      exact dvd_sum fun i _ => ((FlZ_iff hN hm _ _ _).1 h i).mul_left _
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  refine ⟨fun h => ?_, k _ _⟩
  have := k _ v h
  rwa [show (fun ω => v *ᵥ u *ᵥ Z ω) = Z from funext fun ω => by rw [mulVec_mulVec, hv, one_mulVec]] at this
theorem dg_one (hN : N = q ^ I) {Z : Ω → R → ZMod N} (h : Unif Z) : Dg (FlZ q Z) I fun ω n r => dig q n (Z ω r) := by
  refine ⟨h.compP (unif_equiv (.ofBijective (fun (x : R → ZMod N) (n : Fin I) r => dig q n (x r))
    ((bijective_iff_injective_and_card _).2 ⟨fun x y e => funext fun r => ?_, ?_⟩))), fun m hm a b => ?_⟩
  · simpa [ZMod.val_injective N |>.eq_iff] using (hi_iff hN (Nat.zero_le _) (x r) (y r)).2 fun n _ => congrFun (congrFun e n) r
  · simp only [card_fun, ZMod.card, Fintype.card_fin]; rw [hN, ← pow_mul, ← pow_mul, mul_comm]
  · refine funext_iff.trans ⟨fun x n l => funext fun r => (low_iff _ _ _).1 (x r) _ l,
      fun x r => (low_iff _ _ _).2 fun n l => congrFun (x ⟨n, by omega⟩ l) r⟩
theorem coneSystems_lemma6 [DecidableEq R] (hN : N = q ^ I) {Z : Ω → R → ZMod N} (h : Unif Z) {u : Matrix R R (ZMod N)} (hu : IsUnit u) :
    Dg (FlZ q Z) I fun ω n r => dig q n ((u *ᵥ Z ω) r) := by
  have := dg_one hN (h.compP (unif_equiv (.ofBijective u.mulVec (Finite.injective_iff_bijective.1 (mulVec_injective_of_isUnit hu)))))
  exact ⟨this.1, fun m hm a b => (FlZ_lin hN hm Z hu a b).symm.trans (this.2 m hm a b)⟩
variable {G Y ι : Type} [AddCommGroup G] [AddCommGroup Y] (φ : Y →+ G)
def GK (φ : Y →+ G) : Option (Option ι) ⊕ ι → Type
  | .inl none => G ⧸ φ.range
  | .inl (some _) => φ.range
  | .inr _ => φ.ker
instance [Fintype G] [Fintype Y] : ∀ k : Option (Option ι) ⊕ ι, Fintype (GK φ k)
  | .inl none => show Fintype (G ⧸ φ.range) from .ofFinite _
  | .inl (some _) => show Fintype φ.range from .ofFinite _
  | .inr _ => show Fintype φ.ker from .ofFinite _
end PeriodBoundConeSystems.EG
