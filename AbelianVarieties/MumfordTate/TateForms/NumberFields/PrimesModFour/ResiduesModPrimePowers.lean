import Mathlib

open NumberField
namespace MumfordTateTateForms.VJ

theorem not_dvd_two_mul_of_dvd_sq_add_one {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (c : ℤ) (hc : (p : ℤ) ∣ c ^ 2 + 1) :
    ¬ (p : ℤ) ∣ 2 * c := by
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro h2
  rcases hpi.dvd_or_dvd h2 with h2 | h2
  · have h3 : p ∣ 2 := by exact_mod_cast h2
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h3
    omega
  · exact hpi.not_dvd_one ((dvd_add_right (dvd_pow h2 two_ne_zero)).mp hc)

theorem hensel_exists_pow_dvd_sq_add_one {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (d : ℕ) :
    ∃ c : ℤ, (p : ℤ) ^ (d + 1) ∣ c ^ 2 + 1 := by
  haveI := Fact.mk hp
  induction d with
  | zero =>
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
    refine ⟨(y.val : ℤ), ?_⟩
    have : (((y.val : ℤ) ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      linear_combination -hy
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp this
  | succ d ih =>
    obtain ⟨c, k, hk⟩ := ih
    have hc1 : (p : ℤ) ∣ c ^ 2 + 1 := ⟨(p : ℤ) ^ d * k, by rw [hk]; ring⟩
    obtain ⟨u, v, huv⟩ :=
      (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr (not_dvd_two_mul_of_dvd_sq_add_one hp h c hc1)
    refine ⟨c + (p : ℤ) ^ (d + 1) * (-(k * v)), k * u + (p : ℤ) ^ d * (k * v) ^ 2, ?_⟩
    linear_combination hk - (p : ℤ) ^ (d + 1) * k * huv

theorem gaussianInt_equiv_sqrtd_mul_self {O : Type} [CommRing O] (g : GaussianInt ≃+* O) :
    g Zsqrtd.sqrtd * g Zsqrtd.sqrtd = -1 := by
  rw [← map_mul, Zsqrtd.dmuld]
  simp

theorem gaussianInt_equiv_eq_re_add_im {O : Type} [CommRing O] (g : GaussianInt ≃+* O) (z : GaussianInt) :
    g z = (z.re : O) + g Zsqrtd.sqrtd * z.im := by
  have hz : z = (z.re : GaussianInt) + Zsqrtd.sqrtd * (z.im : GaussianInt) := by ext <;> simp
  conv_lhs => rw [hz]
  simp only [map_add, map_mul, map_intCast]

theorem rank_two {L : Type} [Field L] [NumberField L] (g : GaussianInt ≃+* 𝓞 L) : Module.finrank ℚ L = 2 := by
  rw [← RingOfIntegers.rank, ← g.toAddEquiv.toIntLinearEquiv.finrank_eq]
  let e : GaussianInt ≃ₗ[ℤ] (ℤ × ℤ) :=
    { toFun := fun z => (z.re, z.im)
      invFun := fun q => ⟨q.1, q.2⟩
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun n z => by ext <;> simp
      left_inv := fun z => rfl
      right_inv := fun q => rfl }
  rw [e.finrank_eq]
  simp

variable {O : Type} [CommRing O] (g : GaussianInt ≃+* O) {p : ℕ} (hp : p.Prime) (h : p % 4 = 1)
include g hp h

theorem intCast_mem_maximal_iff_dvd {I : Ideal O} (m : I.IsMaximal) (e : (p : O) ∈ I) (n : ℤ) :
    (n : O) ∈ I ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hnd
    obtain ⟨u, v, huv⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd
    apply m.ne_top
    rw [Ideal.eq_top_iff_one]
    have : ((u * p + v * n : ℤ) : O) ∈ I := by
      push_cast
      exact I.add_mem (I.mul_mem_left _ e) (I.mul_mem_left _ hn)
    rwa [huv, Int.cast_one] at this
  · rintro ⟨k, rfl⟩
    push_cast
    exact I.mul_mem_right _ e

theorem vjg_key {I : Ideal O} (m : I.IsMaximal) (e : (p : O) ∈ I) (d : ℕ) :
    ∃ s : ℤ, g Zsqrtd.sqrtd - s ∈ I ^ d := by
  rcases d with _ | d
  · exact ⟨0, by simp⟩
  obtain ⟨c, k, hk⟩ := hensel_exists_pow_dvd_sq_add_one hp h d
  have hc1 : (p : ℤ) ∣ c ^ 2 + 1 := ⟨(p : ℤ) ^ d * k, by rw [hk]; ring⟩
  have nd := not_dvd_two_mul_of_dvd_sq_add_one hp h c hc1
  have hj := gaussianInt_equiv_sqrtd_mul_self g
  have hk' : (c : O) ^ 2 + 1 = (p : O) ^ (d + 1) * k := by
    have := congrArg (Int.cast : ℤ → O) hk
    push_cast at this
    exact this
  have hprod : ∀ s : ℤ, s = c ∨ s = -c →
      (g Zsqrtd.sqrtd - s) * (g Zsqrtd.sqrtd + s) ∈ I ^ (d + 1) := by
    intro s hs
    have hs2 : (s : O) ^ 2 = (c : O) ^ 2 := by rcases hs with rfl | rfl <;> push_cast <;> ring
    have : (g Zsqrtd.sqrtd - s) * (g Zsqrtd.sqrtd + s) = -((p : O) ^ (d + 1) * k) := by
      linear_combination hj - hs2 - hk'
    rw [this]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow e _))
  obtain ⟨s, hs, hin⟩ : ∃ s : ℤ, (s = c ∨ s = -c) ∧ g Zsqrtd.sqrtd - s ∈ I := by
    rcases m.isPrime.mem_or_mem (Ideal.pow_le_self (Nat.succ_ne_zero d) (hprod c (Or.inl rfl)))
      with h1 | h1
    · exact ⟨c, Or.inl rfl, h1⟩
    · exact ⟨-c, Or.inr rfl, by push_cast; rwa [sub_neg_eq_add]⟩
  have hout : g Zsqrtd.sqrtd + s ∉ I := by
    intro h2
    have h3 : ((2 * s : ℤ) : O) ∈ I := by
      have := I.sub_mem h2 hin
      push_cast
      convert this using 1
      ring
    rw [intCast_mem_maximal_iff_dvd g hp h m e] at h3
    apply nd
    rcases hs with rfl | rfl
    · exact h3
    · simpa using h3
  have hcop : IsCoprime (I ^ (d + 1)) (Ideal.span {g Zsqrtd.sqrtd + s}) := by
    apply IsCoprime.pow_left
    rw [Ideal.isCoprime_iff_exists]
    obtain ⟨y, i, hi, hyi⟩ := m.exists_inv hout
    exact ⟨i, hi, y * (g Zsqrtd.sqrtd + s), Ideal.mem_span_singleton'.mpr ⟨y, rfl⟩, by
      rw [← hyi]; ring⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Ideal.isCoprime_iff_exists.mp hcop
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨s, ?_⟩
  have : g Zsqrtd.sqrtd - s = (g Zsqrtd.sqrtd - s) * a +
      r * ((g Zsqrtd.sqrtd - s) * (g Zsqrtd.sqrtd + s)) := by
    linear_combination (-(g Zsqrtd.sqrtd - s)) * hab - (g Zsqrtd.sqrtd - s) * hr
  rw [this]
  exact add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ (hprod s hs))

theorem ex_place : ∃ I : Ideal O, I.IsMaximal ∧ (p : O) ∈ I ∧ (p : O) ∉ I ^ 2 := by
  haveI := Fact.mk hp
  haveI : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨c, hc⟩ := hensel_exists_pow_dvd_sq_add_one hp h 1
  have hr : (c : ZMod (p ^ 2)) * c = ((-1 : ℤ) : ZMod (p ^ 2)) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (c ^ 2 + 1) (p ^ 2)).mpr (by push_cast; simpa using hc)
    push_cast at this ⊢
    linear_combination this
  let φ₂ : O →+* ZMod (p ^ 2) := (Zsqrtd.lift ⟨(c : ZMod (p ^ 2)), hr⟩).comp g.symm.toRingHom
  let π : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p)
  have hker : ∀ y : ZMod (p ^ 2), π y = 0 → ∃ t : ℕ, y = (p : ZMod (p ^ 2)) * t := by
    intro y hy
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at hy
    obtain ⟨t, ht⟩ := hy
    exact ⟨t, by rw [← ZMod.natCast_zmod_val y, ht]; push_cast; ring⟩
  refine ⟨RingHom.ker (π.comp φ₂), ?_, ?_, ?_⟩
  · apply RingHom.ker_isMaximal_of_surjective
    intro y
    exact ⟨(y.val : O), by simp⟩
  · rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
  · intro hmem
    have hle : RingHom.ker (π.comp φ₂) ^ 2 ≤ RingHom.ker φ₂ := by
      rw [sq]
      apply Ideal.mul_le.mpr
      intro r hr s hs
      rw [RingHom.mem_ker] at hr hs ⊢
      obtain ⟨t1, ht1⟩ := hker _ hr
      obtain ⟨t2, ht2⟩ := hker _ hs
      rw [map_mul, ht1, ht2]
      have : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self _
      push_cast at this
      linear_combination (t1 * t2 : ZMod (p ^ 2)) * this
    have := hle hmem
    rw [RingHom.mem_ker, map_natCast, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd hp.pos this
    nlinarith [hp.two_le]

theorem res_int {I : Ideal O} (m : I.IsMaximal) (e : (p : O) ∈ I) (x : O) : ∃ a : ℤ, x - a ∈ I := by
  obtain ⟨s, hs⟩ := vjg_key g hp h m e 1
  obtain ⟨y, rfl⟩ := g.surjective x
  refine ⟨y.re + s * y.im, ?_⟩
  rw [gaussianInt_equiv_eq_re_add_im g y]
  convert I.mul_mem_left (y.im : O) (by simpa using hs) using 1
  push_cast; ring

theorem res_card {I : Ideal O} (m : I.IsMaximal) (e : (p : O) ∈ I) : Nat.card (O ⧸ I) = p := by
  let f : ℤ →+* O ⧸ I := (Ideal.Quotient.mk I).comp (Int.castRingHom O)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨a, ha⟩ := res_int g hp h m e x
    exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩
  have hker : RingHom.ker f = Ideal.span {(p : ℤ)} := by
    ext n
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, ← intCast_mem_maximal_iff_dvd g hp h m e n]
    exact Ideal.Quotient.eq_zero_iff_mem
  calc Nat.card (O ⧸ I) = Nat.card (ℤ ⧸ RingHom.ker f) :=
        Nat.card_congr (RingHom.quotientKerEquivOfSurjective hf).toEquiv.symm
    _ = Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) := by rw [hker]
    _ = Nat.card (ZMod p) := Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv
    _ = p := Nat.card_zmod p

end MumfordTateTateForms.VJ
