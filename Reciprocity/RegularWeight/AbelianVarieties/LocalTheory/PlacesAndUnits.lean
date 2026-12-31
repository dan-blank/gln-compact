import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
noncomputable section
namespace IwahoriModel.PlacesAboveResidueChar
open Ideal
variable {O : Type} [CommRing O] [StarRing O] {W : Type} [Fintype W] (L : SplitPlaceIdempotents O W)
def place (w : W) : Ideal O := span {(L.l : O)} ⊔ span {1 - L.e w}
theorem l_mem (w : W) : (L.l : O) ∈ place L w := mem_sup_left (mem_span_singleton_self _)
theorem e_mem (w : W) : 1 - L.e w ∈ place L w := mem_sup_right (mem_span_singleton_self _)
omit [StarRing O] in
theorem mem_two {a b x : O} : x ∈ span {a} ⊔ span {b} ↔ ∃ c d, x = a * c + b * d := by
  constructor
  · intro h
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 hy
    obtain ⟨d, rfl⟩ := mem_span_singleton'.1 hz
    exact ⟨c, d, by ring⟩
  · rintro ⟨c, d, rfl⟩
    exact add_mem (mem_sup_left (mul_mem_right _ _ (mem_span_singleton_self _)))
      (mem_sup_right (mul_mem_right _ _ (mem_span_singleton_self _)))
theorem mem_place {w : W} {x : O} : x ∈ place L w ↔ ∃ a b, x = (L.l : O) * a + (1 - L.e w) * b := mem_two
theorem idem_dvd (w : W) : (L.l : O) ∣ L.e w * (1 - L.e w) := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := Finset.dvd_sum fun u hu => by
    obtain ⟨c, hc⟩ := L.e_orth w u (Finset.ne_of_mem_erase hu).symm
    exact ⟨c, hc⟩
  obtain ⟨c, hc⟩ := h1
  have h2 : L.e w * ∑ u, L.e u = L.e w * L.e w + ∑ u ∈ Finset.univ.erase w, L.e w * L.e u := by
    rw [Finset.mul_sum, Finset.add_sum_erase _ (fun u => L.e w * L.e u) (Finset.mem_univ w)]
  rw [hb, hc] at h2
  exact ⟨c - L.e w * b, by linear_combination h2⟩
theorem coprime_place {u w : W} (h : u ≠ w) : IsCoprime (place L u) (place L w) := by
  obtain ⟨b, hb⟩ := L.e_orth u w h
  rw [isCoprime_iff_exists]
  refine ⟨(1 - L.e u) + (L.l : O) * b, add_mem (e_mem L u) (mul_mem_right _ _ (l_mem L u)),
    L.e u * (1 - L.e w), mul_mem_left _ _ (e_mem L w), by linear_combination -hb⟩
theorem prod_dvd : (L.l : O) ∣ ∏ u, (1 - L.e u) := by
  classical
  obtain ⟨b, hb⟩ := L.e_sum
  have h1 : (L.l : O) ∣ (∏ u, (1 - L.e u)) * ∑ v, L.e v := by
    rw [Finset.mul_sum]
    refine Finset.dvd_sum fun v _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    obtain ⟨c, hc⟩ := idem_dvd L v
    exact ⟨c * ∏ u ∈ Finset.univ.erase v, (1 - L.e u), by linear_combination (∏ u ∈ Finset.univ.erase v, (1 - L.e u)) * hc⟩
  obtain ⟨c, hc⟩ := h1
  rw [hb] at hc
  exact ⟨c - (∏ u, (1 - L.e u)) * b, by linear_combination hc⟩
theorem prod_aux (S : Finset W) : ∏ u ∈ S, place L u ≤ span {(L.l : O)} ⊔ span {∏ u ∈ S, (1 - L.e u)} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine (Ideal.mul_mono_right ih).trans (Ideal.mul_le.2 fun r hr s hs => ?_)
    obtain ⟨p, q, rfl⟩ := (mem_place L).1 hr
    obtain ⟨c, d, rfl⟩ := mem_two.1 hs
    exact mem_two.2 ⟨p * (L.l * c + (∏ u ∈ S, (1 - L.e u)) * d) + (1 - L.e a) * q * c, q * d, by ring⟩
theorem prod_le : ∏ u, place L u ≤ span {(L.l : O)} := by
  refine (prod_aux L _).trans (sup_le le_rfl ?_)
  exact (span_singleton_le_iff_mem _).2 ((mem_span_singleton).2 (prod_dvd L))
theorem prod_pow_le (n : ℕ) : ∏ u, place L u ^ n ≤ span {(L.l : O) ^ n} := by
  rw [Finset.prod_pow, ← span_singleton_pow]
  exact Ideal.pow_right_mono (prod_le L) n
theorem pow_le (w : W) (n : ℕ) : place L w ^ (n + n) ≤ span {(L.l : O) ^ n} ⊔ span {(1 - L.e w) ^ n} := by
  rw [← span_singleton_pow, ← span_singleton_pow]
  exact Ideal.sup_pow_add_le_pow_sup_pow
theorem unitAt_iff_isCoprime (w : W) (b : O) : L.IsUnitAtPlace w b ↔ IsCoprime (span {b}) (place L w) := by
  constructor
  · intro h
    obtain ⟨m, y, hy⟩ := L.split w b
    have hm : IsCoprime m (L.l : ℤ) := by
      refine (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 fun hd => ?_)
      obtain ⟨k, hk⟩ := Int.natCast_dvd.2 hd
      exact h (k * L.e w + y) (by rw [hy, hk]; push_cast; ring)
    obtain ⟨u, v, huv⟩ := hm
    have h1 : (u : O) * m + v * L.l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) huv
    rw [isCoprime_iff_exists]
    refine ⟨b * (u * L.e w), mul_mem_right _ _ (mem_span_singleton_self _),
      (L.l : O) * (v * L.e w - u * y) + (1 - L.e w), add_mem (mul_mem_right _ _ (l_mem L w)) (e_mem L w), ?_⟩
    linear_combination (u : O) * hy + L.e w * h1
  · intro h b' hb
    obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hi
    obtain ⟨p, q, rfl⟩ := (mem_place L).1 hj
    obtain ⟨c, hc⟩ := idem_dvd L w
    refine L.e_ne w (a * b' + p * L.e w + q * c) ?_
    linear_combination (-L.e w) * hij + a * hb + q * hc
theorem unitAt_idempotent (w : W) : L.IsUnitAtPlace w (L.e w) := by
  intro b' hb
  obtain ⟨c, hc⟩ := idem_dvd L w
  exact L.e_ne w (b' + c) (by linear_combination hb + hc)
theorem unitAt_one₂ (w : W) : L.IsUnitAtPlace w 1 := fun b' hb => L.e_ne w b' (by rwa [one_mul] at hb)
theorem unitAt_mul₂ (w : W) {b b' : O} (h : L.IsUnitAtPlace w b) (h' : L.IsUnitAtPlace w b') : L.IsUnitAtPlace w (b * b') := by
  rw [unitAt_iff_isCoprime] at h h' ⊢
  rw [← span_singleton_mul_span_singleton]
  exact IsCoprime.mul_left h h'
theorem unitAt_conj_star_of_unitAt (w : W) (b : O) (h : L.IsUnitAtPlace w b) : L.IsUnitAtPlace (L.c w) (star b) := by
  intro b' hb
  obtain ⟨y, hy⟩ := L.e_star (L.c w)
  rw [L.cc] at hy
  have h1 := congrArg star hb
  simp only [star_mul', star_star, star_natCast] at h1
  rw [hy] at h1
  exact h (star b' - b * y) (by linear_combination h1)
theorem unitAt_iff_unitAt_conj_star (w : W) (b : O) : L.IsUnitAtPlace w b ↔ L.IsUnitAtPlace (L.c w) (star b) :=
  ⟨unitAt_conj_star_of_unitAt L w b, fun h => by simpa [L.cc] using unitAt_conj_star_of_unitAt L (L.c w) _ h⟩
theorem ne_zero_of_unitAt (w : W) {b : O} (h : L.IsUnitAtPlace w b) : b ≠ 0 := by
  rintro rfl
  exact h 0 (by simp)
theorem unitAt_natCast_of_not_dvd (w : W) {n : ℕ} (h : ¬ L.l ∣ n) : L.IsUnitAtPlace w n := by
  intro b' hb
  have hc : IsCoprime (n : ℤ) (L.l : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd L.prime).2 h))
  obtain ⟨u, v, huv⟩ := hc
  have h1 : (u : O) * n + v * L.l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → O) huv
  exact L.e_ne w (u * b' + v * L.e w) (by linear_combination (-L.e w) * h1 + (u : O) * hb)
theorem core (w : W) (n : ℕ) : ∃ b, L.IsUnitAtPlace w b ∧ b - 1 ∈ place L w ^ (n + 1) ∧
    (∃ z, (1 - L.e w) ^ (n + 1) * b = (L.l : O) ^ (n + 1) * z) ∧ ∀ u, u ≠ w → b ∈ place L u ^ (n + 1) := by
  classical
  have hc : IsCoprime (place L w ^ (n + 1)) (∏ u ∈ Finset.univ.erase w, place L u ^ (n + 1)) :=
    IsCoprime.prod_right fun u hu => IsCoprime.pow (coprime_place L (Finset.ne_of_mem_erase hu).symm)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 hc
  have h1 : j - 1 ∈ place L w ^ (n + 1) := by
    have : j - 1 = -i := by linear_combination hij
    rw [this]; exact neg_mem hi
  refine ⟨j, ?_, h1, ?_, fun u hu => ?_⟩
  · rw [unitAt_iff_isCoprime, isCoprime_iff_exists]
    refine ⟨j, mem_span_singleton_self _, 1 - j, ?_, by ring⟩
    have := Ideal.pow_le_self (I := place L w) (Nat.succ_ne_zero n) h1
    rw [← neg_sub]; exact neg_mem this
  · have h2 : (1 - L.e w) ^ (n + 1) * j ∈ ∏ u, place L u ^ (n + 1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
      exact mul_mem_mul (pow_mem_pow (e_mem L w) _) hj
    obtain ⟨z, hz⟩ := mem_span_singleton'.1 (prod_pow_le L _ h2)
    exact ⟨z, by rw [← hz]; ring⟩
  · exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun u => place L u ^ (n + 1))
      (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)) hj
theorem mem_pow {w : W} {n : ℕ} {x : O} (h : x ∈ place L w ^ (n + n + 1)) :
    ∃ a c, x = (L.l : O) ^ n * a + (1 - L.e w) ^ n * c :=
  mem_two.1 (by
    have := pow_le L w n (Ideal.pow_le_pow_right (Nat.le_succ _) h)
    exact this)
theorem exists_inverse_mod_pow_of_unitAt {w : W} {b : O} (h : L.IsUnitAtPlace w b) (n : ℕ) :
    ∃ b' a c, b * b' = 1 + (L.l : O) ^ n * a + (1 - L.e w) ^ n * c := by
  have h1 : IsCoprime (span {b}) (place L w ^ (n + n + 1)) := IsCoprime.pow_right ((unitAt_iff_isCoprime L w b).1 h)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h1
  obtain ⟨d, rfl⟩ := mem_span_singleton'.1 hi
  obtain ⟨a, c, rfl⟩ := mem_pow L hj
  exact ⟨d, -a, -c, by linear_combination hij⟩
theorem top_of (I : Ideal O) (r : ℕ) (h : (L.l : O) ^ r ∈ I) (hu : ∀ u, ∃ b ∈ I, L.IsUnitAtPlace u b) : (1 : O) ∈ I := by
  have h1 : IsCoprime I (∏ u, place L u ^ r) := IsCoprime.prod_right fun u _ => by
    obtain ⟨b, hb, hU⟩ := hu u
    obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 ((unitAt_iff_isCoprime L u b).1 hU)
    exact IsCoprime.pow_right (isCoprime_iff_exists.2 ⟨i, (span_singleton_le_iff_mem _).2 hb hi, j, hj, hij⟩)
  obtain ⟨i, hi, j, hj, hij⟩ := isCoprime_iff_exists.1 h1
  rw [← hij]
  exact add_mem hi ((span_singleton_le_iff_mem _).2 h (prod_pow_le L r hj))
theorem ring_clause (w : W) : L.IsUnitAtPlace w 1 ∧ L.IsUnitAtPlace w (L.e w) ∧ (∀ b b', L.IsUnitAtPlace w b → L.IsUnitAtPlace w b' → L.IsUnitAtPlace w (b * b')) ∧
    (∀ b, L.IsUnitAtPlace w b ↔ L.IsUnitAtPlace (L.c w) (star b)) ∧ (∀ b, L.IsUnitAtPlace w b → b ≠ 0) ∧ (∀ n : ℕ, ¬ L.l ∣ n → L.IsUnitAtPlace w n) ∧
    ∀ n : ℕ, ∃ b, L.IsUnitAtPlace w b ∧ (∃ b' b'', b - 1 = (L.l : O) ^ n * b' + (1 - L.e w) ^ n * b'') ∧
      ∀ u, u ≠ w → ∃ b' b'', b = (L.l : O) ^ n * b' + (1 - L.e u) ^ n * b'' := by
  refine ⟨unitAt_one₂ L w, unitAt_idempotent L w, fun _ _ => unitAt_mul₂ L w, unitAt_iff_unitAt_conj_star L w, fun _ => ne_zero_of_unitAt L w, fun _ => unitAt_natCast_of_not_dvd L w, fun n => ?_⟩
  obtain ⟨b, hU, h1, -, h2⟩ := core L w (n + n)
  exact ⟨b, hU, mem_pow L h1, fun u hu => mem_pow L (h2 u hu)⟩
end IwahoriModel.PlacesAboveResidueChar
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open scoped TensorProduct
noncomputable section
namespace IwahoriModel.ModuliPoints
def TanLow : Prop := ∀ (κ : Type) [Field κ] (p g n r : ℕ) (X : UnitaryShimuraModels.AbS κ g) (d : X.Lie) (S : IwahoriModel.PointSubfunctor X) (b : Fin r → d.V),
  p.Prime → (p : κ) = 0 → S.IsGrp → UnitaryShimuraModels.Ord X S n → LinearIndependent κ b → (∀ i, IwahoriModel.TanIn d S (b i)) → p ^ r ≤ n
namespace DerivationMonomials
variable {κ : Type} [Field κ] {A : Type} [CommRing A] [Algebra κ A] {ι : Type} [DecidableEq ι]
def mono (x : ι → A) (m : Multiset ι) : A := (m.map x).prod
@[simp] theorem mono_zero (x : ι → A) : mono x 0 = 1 := by simp [mono]
@[simp] theorem mono_cons (x : ι → A) (j : ι) (m : Multiset ι) : mono x (j ::ₘ m) = x j * mono x m := by simp [mono]
section
variable (ε : A →ₐ[κ] κ)
theorem der_pow (E : Derivation κ A A) (k : ℕ) : ∀ u ∈ RingHom.ker ε ^ (k + 1), E u ∈ RingHom.ker ε ^ k := by
  induction k with
  | zero => intro u _; simp
  | succ k ih =>
    intro u hu
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu (fun a ha c hc => ?_) (fun a c ha hc => ?_)
    · rw [E.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · exact Ideal.mul_mem_right _ _ ha
      · rw [pow_succ, mul_comm c]; exact Ideal.mul_mem_mul (ih a ha) hc
    · rw [map_add]; exact Ideal.add_mem _ ha hc
variable {x : ι → A} (hx : ∀ j, ε (x j) = 0)
include hx
theorem mono_mem (m : Multiset ι) : mono x m ∈ RingHom.ker ε ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    rw [mono_cons, Multiset.card_cons, pow_succ, mul_comm (RingHom.ker ε ^ _)]
    exact Ideal.mul_mem_mul (hx j) ih
variable {D : ι → Derivation κ A A} (hD : ∀ i j, ε (D i (x j)) = if i = j then 1 else 0)
include hD
theorem leib (a : ι) (m : Multiset ι) :
    D a (mono x m) - (m.count a : A) * mono x (m.erase a) ∈ RingHom.ker ε ^ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons j m ih =>
    have hy : D a (x j) - (if a = j then 1 else 0) ∈ RingHom.ker ε := by
      rw [RingHom.mem_ker, map_sub, hD a j]; split_ifs <;> simp
    have h1 : x j * (D a (mono x m) - (m.count a : A) * mono x (m.erase a)) ∈ RingHom.ker ε ^ (Multiset.card m + 1) := by
      rw [pow_succ, mul_comm (RingHom.ker ε ^ _)]; exact Ideal.mul_mem_mul (hx j) ih
    have h2 : (D a (x j) - (if a = j then 1 else 0)) * mono x m ∈ RingHom.ker ε ^ (Multiset.card m + 1) := by
      rw [pow_succ, mul_comm (RingHom.ker ε ^ _)]; exact Ideal.mul_mem_mul hy (mono_mem ε hx m)
    rw [Multiset.card_cons]
    have h3 := Ideal.add_mem _ h1 h2
    convert h3 using 1
    rw [mono_cons, (D a).leibniz, smul_eq_mul, smul_eq_mul]
    by_cases h : a = j
    · subst h
      rw [Multiset.erase_cons_head, Multiset.count_cons_self]
      by_cases hm : a ∈ m
      · have : mono x m = x a * mono x (m.erase a) := by rw [← mono_cons, Multiset.cons_erase hm]
        rw [if_pos rfl]; push_cast; rw [show mono x m = x a * mono x (m.erase a) from this]; ring
      · rw [Multiset.count_eq_zero_of_notMem hm, if_pos rfl]; push_cast; ring
    · rw [Multiset.erase_cons_tail m (Ne.symm h), Multiset.count_cons_of_ne h, if_neg h, mono_cons]; ring

theorem pair {p : ℕ} [CharP κ p] (e : Multiset ι) (he : ∀ i, e.count i < p) : ∃ Θ : A →ₗ[κ] A,
    (∀ u ∈ RingHom.ker ε ^ (Multiset.card e + 1), ε (Θ u) = 0) ∧ ε (Θ (mono x e)) ≠ 0 ∧
    ∀ m, m ≠ e → Multiset.card e ≤ Multiset.card m → ε (Θ (mono x m)) = 0 := by
  induction e using Multiset.induction_on with
  | empty =>
    refine ⟨LinearMap.id, fun u hu => by simpa using hu, by simp, fun m hm _ => ?_⟩
    have h1 := mono_mem ε hx m
    have h2 : 1 ≤ Multiset.card m := Multiset.card_pos.2 hm
    exact Ideal.pow_le_self (by omega) h1
  | cons a e ih =>
    obtain ⟨Θ, h1, h2, h3⟩ := ih fun i => by
      have := he i
      rcases eq_or_ne i a with rfl | h
      · rw [Multiset.count_cons_self] at this; omega
      · rwa [Multiset.count_cons_of_ne h] at this
    have hc : ((a ::ₘ e).count a : κ) ≠ 0 := fun h0 => by
      have := (CharP.cast_eq_zero_iff κ p _).1 h0
      have h4 := Nat.le_of_dvd (by rw [Multiset.count_cons_self]; omega) this
      have := he a
      omega
    have key : ∀ m, Multiset.card e + 1 ≤ Multiset.card m → ε (Θ (D a (mono x m))) =
        (m.count a : κ) * ε (Θ (mono x (m.erase a))) := fun m hm => by
      have h5 := Ideal.pow_le_pow_right hm (leib ε hx hD a m)
      have h6 := h1 _ h5
      have h7 : (m.count a : A) * mono x (m.erase a) = (m.count a : κ) • mono x (m.erase a) := by
        rw [Algebra.smul_def]; simp
      rw [h7, map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at h6
      simpa using h6
    refine ⟨Θ ∘ₗ (D a).toLinearMap, fun u hu => ?_, ?_, fun m hm hcard => ?_⟩
    · rw [Multiset.card_cons] at hu
      exact h1 _ (der_pow ε (D a) _ u hu)
    · have := key (a ::ₘ e) (by simp)
      change ε (Θ (D a (mono x (a ::ₘ e)))) ≠ 0
      rw [this, Multiset.erase_cons_head]
      exact mul_ne_zero hc h2
    · rw [Multiset.card_cons] at hcard
      change ε (Θ (D a (mono x m))) = 0
      rw [key m hcard]
      by_cases ha : a ∈ m
      · rw [h3 _ (fun h => hm (by rw [← h, Multiset.cons_erase ha])) (by rw [Multiset.card_erase_of_mem ha, Nat.pred_eq_sub_one]; omega), mul_zero]
      · rw [Multiset.count_eq_zero_of_notMem ha]; simp
def enc [Fintype ι] {p : ℕ} (f : ι → Fin p) : Multiset ι := ∑ i, (f i : ℕ) • {i}
omit hx hD in
theorem count_encoding [Fintype ι] {p : ℕ} (f : ι → Fin p) (i : ι) : (enc f).count i = f i := by
  simp [enc, Multiset.count_sum', Multiset.count_singleton]
theorem indep [Fintype ι] {p : ℕ} [CharP κ p] : LinearIndependent κ (fun f : ι → Fin p => mono x (enc f)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc f₁
  by_contra hf
  obtain ⟨f, hf1, hf2⟩ := Finset.exists_min_image (Finset.univ.filter fun f => c f ≠ 0)
    (fun f => Multiset.card (enc f)) ⟨f₁, by simpa using hf⟩
  obtain ⟨Θ, -, h2, h3⟩ := pair ε hx hD (p := p) (enc f) (fun i => by rw [count_encoding]; exact (f i).2)
  have := congrArg (fun u => ε (Θ u)) hc
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  rw [Finset.sum_eq_single f (fun f' _ hne => ?_) (by simp)] at this
  · exact (mul_ne_zero (by simpa using hf1) h2) this
  · by_cases h0 : c f' = 0
    · simp [h0]
    · rw [h3 _ (fun h => hne (funext fun i => Fin.ext (by rw [← count_encoding, h, count_encoding]))) (hf2 _ (by simpa using h0)), mul_zero]
end
theorem dual_basis [Finite ι] {M : Type} [AddCommGroup M] [Module κ M] (β : ι → M →ₗ[κ] κ) (hb : LinearIndependent κ β) :
    ∃ x : ι → M, ∀ i j, β i (x j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  have hs : LinearMap.range (LinearMap.pi β) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hf (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    have h0 := Fintype.linearIndependent_iff.1 hb (fun i => f (Pi.single i 1)) (LinearMap.ext fun u => by
      have := hle (LinearMap.mem_range_self (LinearMap.pi β) u)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at this
      have hsg : ∀ i : ι, (fun j : ι => if i = j then (1 : κ) else 0) = Pi.single i 1 := fun i => by
        ext j; by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      simp only [hsg] at this
      simpa [mul_comm] using this) i
    simpa using h0
  have hx : ∀ j, ∃ u, LinearMap.pi β u = Pi.single j 1 := fun j => LinearMap.range_eq_top.1 hs _
  choose x hx using hx
  refine ⟨x, fun i j => ?_⟩
  have := congrFun (hx j) i
  simpa [Pi.single_apply] using this
theorem lower_alg [Fintype ι] [Module.Finite κ A] {p : ℕ} [CharP κ p] (ε : A →ₐ[κ] κ) (D : ι → Derivation κ A A)
    (h : LinearIndependent κ fun i => ε.toLinearMap ∘ₗ (D i).toLinearMap) : p ^ Fintype.card ι ≤ Module.finrank κ A := by
  obtain ⟨x, hx⟩ := dual_basis _ h
  have := (indep ε (x := fun j => x j - algebraMap κ A (ε (x j))) (by simp) (D := D) (fun i j => by
    have := hx i j
    simpa using this) (p := p)).fintype_card_le_finrank
  simpa using this
end DerivationMonomials
end IwahoriModel.ModuliPoints
end
end
