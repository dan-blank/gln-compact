import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
section

open scoped Classical

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ}

variable [NeZero N]

theorem val_neg_add {y : ZMod N} (hy : y ≠ 0) : y.val + (-y).val = N := by
  have : NeZero y := ⟨hy⟩
  have h := ZMod.val_lt y
  rw [ZMod.val_neg_of_ne_zero]
  omega

theorem sum_val (t : ZMod N) (ht : IsUnit t) : 2 * ∑ y : ZMod N, ((t * y).val : ℤ) = N * (N - 1) := by
  obtain ⟨v, rfl⟩ := ht
  have e : ∑ y : ZMod N, (((v : ZMod N) * y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Units.mulLeft v) fun y : ZMod N => (y.val : ℤ)
  have e' : ∑ y : ZMod N, ((-y).val : ℤ) = ∑ y : ZMod N, (y.val : ℤ) :=
    Equiv.sum_comp (Equiv.neg (ZMod N)) fun y : ZMod N => (y.val : ℤ)
  have s : ∑ y : ZMod N, ((y.val : ℤ) + ((-y).val : ℤ)) = ∑ y : ZMod N, (if y = 0 then 0 else (N : ℤ)) :=
    Finset.sum_congr rfl fun y _ => by
      split_ifs with h
      · simp [h]
      · exact_mod_cast val_neg_add h
  rw [Finset.sum_add_distrib, e', Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
    Finset.filter_not, Finset.filter_eq' Finset.univ (0 : ZMod N), if_pos (Finset.mem_univ _),
    Finset.card_sdiff_of_subset (by simp), Finset.card_univ, ZMod.card, Finset.card_singleton] at s
  have : 1 ≤ N := (NeZero.pos N)
  rw [e, two_mul, s, nsmul_eq_mul, Nat.cast_sub this]
  push_cast
  ring

theorem val_add_split (a b : ZMod N) :
    ((a + b).val : ℤ) = a.val + b.val - N * (if N ≤ a.val + b.val then 1 else 0) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  rw [ZMod.val_add]
  split_ifs with h
  · have : (a.val + b.val) % N = a.val + b.val - N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [this]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sum_fin (F : ZMod N → ℤ) : ∑ k : Fin N, F (k.val : ZMod N) = ∑ y : ZMod N, F y := by
  have bij : Function.Bijective (fun k : Fin N => (k.val : ZMod N)) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b e => ?_, by simp [ZMod.card]⟩
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
    rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
    exact Fin.ext this
  exact Function.Bijective.sum_comp bij F

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent
variable {N n u : ℕ}

lemma ex_prim (hN : 0 < N) : ∃ ζ : Qb, IsPrimitiveRoot ζ N := by
  have : NeZero N := ⟨hN.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot Qb N

lemma exists_exponent_actsOnRootsOfUnityByPow (hN : 0 < N) (g : G) : ∃ a : ZMod N, DworkFamily.ActsOnRootsOfUnityByPow N g a := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 : (g ζ) ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one h1
  refine ⟨(i : ZMod N), fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem ex_t {K : Type} [Field K] (hN : 0 < N) (f f₀ : Qb →+* K) :
    ∃ t : ZMod N, IsUnit t ∧ ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have h0 := hζ.map_of_injective f₀.injective
  obtain ⟨i, hi, e⟩ := h1.eq_pow_of_pow_eq_one h0.pow_eq_one
  refine ⟨(i : ZMod N), ?_, fun z hz => ?_⟩
  · refine (ZMod.isUnit_iff_coprime i N).2 ((h1.pow_iff_coprime hN i).1 ?_)
    rw [e]
    exact h0
  · obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, map_pow, map_pow, ← e, ← pow_mul, ← pow_mul, mul_comm]

theorem uniq_t {K : Type} [Field K] (hN : 0 < N) (f f₀ : Qb →+* K) {t t' : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t.val) (h' : ∀ z : Qb, z ^ N = 1 → f₀ z = f z ^ t'.val) : t = t' := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  have h1 := hζ.map_of_injective f.injective
  have e := (h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)
  exact ZMod.val_injective N (h1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) e)

theorem embeddingExponent_spec (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {z : Qb} (hz : z ^ N = 1) :
    φ₀ z = f z ^ (tC N φ₀ f).val := by
  obtain ⟨t, -, ht⟩ := ex_t hN f φ₀
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val := ⟨t, ht⟩
  rw [tC, dif_pos h]
  exact h.choose_spec z hz

theorem isUnit_tC (hN : 0 < N) (φ₀ f : Qb →+* ℂ) : IsUnit (tC N φ₀ f) := by
  obtain ⟨t, t0, ht⟩ := ex_t hN f φ₀
  rw [uniq_t hN f φ₀ (fun z hz => embeddingExponent_spec hN φ₀ f hz) ht]
  exact t0

theorem embeddingExponent_eq_of_forall_pow (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {t : ZMod N}
    (h : ∀ z : Qb, z ^ N = 1 → φ₀ z = f z ^ t.val) : tC N φ₀ f = t :=
  uniq_t hN f φ₀ (fun _ hz => embeddingExponent_spec hN φ₀ f hz) h

theorem tOf_eq {l : ℕ} [Fact l.Prime] (hN : 0 < N) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) (j : Qb →+* Ql l) :
    Z.tOf N j (jOf ι φ₀) = tC N φ₀ (ι.toRingHom.comp j) := by
  have e : ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ (tC N φ₀ (ι.toRingHom.comp j)).val := fun z hz => by
    apply ι.injective
    have := embeddingExponent_spec hN φ₀ (ι.toRingHom.comp j) hz
    simpa [jOf] using this
  have h : ∃ t : ZMod N, ∀ z : Qb, z ^ N = 1 → jOf ι φ₀ z = j z ^ t.val := ⟨_, e⟩
  rw [Z.tOf, dif_pos h]
  exact uniq_t hN j _ h.choose_spec e

theorem mul_embeddingExponent_comp (hN : 0 < N) (φ₀ f : Qb →+* ℂ) {g : G} {a : ZMod N} (hg : ActsOnRootsOfUnityByPow N g a) :
    a * tC N φ₀ (f.comp (g : Qb →+* Qb)) = tC N φ₀ f := by
  refine (embeddingExponent_eq_of_forall_pow hN φ₀ f fun z hz => ?_).symm
  have e := embeddingExponent_spec hN φ₀ (f.comp (g : Qb →+* Qb)) hz
  have e' : f (g z) = f z ^ a.val := by rw [hg z hz, map_pow]
  have h1 : (f z) ^ N = 1 := by rw [← map_pow, hz, map_one]
  rw [e]
  show f (g z) ^ _ = _
  rw [e', ← pow_mul, ZMod.val_mul]
  exact pow_eq_pow_mod _ h1


theorem actsOnRootsOfUnityByPow_unique_of_pos (hN : 0 < N) {g : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N g a) (h' : ActsOnRootsOfUnityByPow N g b) : a = b := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := ex_prim hN
  exact ZMod.val_injective N
    (hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ((h ζ hζ.pow_eq_one).symm.trans (h' ζ hζ.pow_eq_one)))

variable {l : ℕ} [Fact l.Prime]

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent
variable {N n u l : ℕ} [Fact l.Prime]

theorem t_const (hN : 0 < N) (φ₀ : Qb →+* ℂ) (ι : Ql l ≃+* ℂ) {Q : Ideal Zb} (hQ : Dec Q ≤ Gal (cyc N))
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j Q) (hj' : PadicHodge.Ind j' Q) :
    tC N φ₀ (ι.toRingHom.comp j) = tC N φ₀ (ι.toRingHom.comp j') := by
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans l).conj Q j j' hj hj'
  have m : PadicHodge.res j γ ∈ Dec Q := by
    rw [← (PadicHodge.trans l).range Q j hj]
    exact ⟨γ, rfl⟩
  refine (embeddingExponent_eq_of_forall_pow hN φ₀ _ fun z hz => ?_).symm
  have e : j' z = j z := by
    rw [hγ, ← PadicHodge.res_spec, mem_Gal_cyc.1 (hQ m) z hz]
  have := embeddingExponent_spec hN φ₀ (ι.toRingHom.comp j) hz
  simpa [e] using this


theorem ex_prime {L : Fld} (fL : FiniteDimensional ℚ L) (hN : 0 < N) (C : ℕ) :
    ∃ p : ℕ, p.Prime ∧ C < p ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → Dec P ≤ Gal L ∧ Dec P ≤ Gal (cyc N) := by
  have fc := fd_cyc hN
  have fS : FiniteDimensional ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fL inferInstance) fc
  have fX : FiniteDimensional ℚ (CyclotomicCompositumGaloisClosure L ⊥ N) := by
    unfold CyclotomicCompositumGaloisClosure
    infer_instance
  have gX : GalOver ⊥ (CyclotomicCompositumGaloisClosure L ⊥ N) := ⟨bot_le, fun g _ x hx => by
    unfold CyclotomicCompositumGaloisClosure at hx ⊢
    have : IsGalois ℚ (IntermediateField.normalClosure ℚ (L ⊔ ⊥ ⊔ cyc N : Fld) Qb) :=
      { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
        to_normal := normalClosure.normal ℚ _ Qb }
    exact ((InfiniteGalois.normal_iff_isGalois _).2 this).conj_mem x hx g⟩
  have leX : (L ⊔ ⊥ ⊔ cyc N : Fld) ≤ CyclotomicCompositumGaloisClosure L ⊥ N := IntermediateField.le_normalClosure _
  obtain ⟨p, pp, Cp, h⟩ := Z.existsSplitPrime_holds _ C fX gX
  exact ⟨p, pp, Cp, fun P hP hp => ⟨(h P hP hp).trans (Gal_anti ((le_sup_left.trans le_sup_left).trans leX)),
    (h P hP hp).trans (Gal_anti (le_sup_right.trans leX))⟩⟩

end DworkFamily.Q.LabelSumCharacterExistence
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DworkFamily.Q.LabelSumCharacterExistence
open PolarisedDeformation DworkFamily.CyclotomicEmbeddingExponent DworkFamily.Z

theorem nat_mem {P : Ideal Zb} (hP : P.IsMaximal) {N : ℕ} (h0 : 0 < N) (m : (N : Zb) ∈ P) :
    ∃ q : ℕ, (q.Prime ∧ q ∣ N) ∧ (q : Zb) ∈ P := by
  have : P.IsPrime := hP.isPrime
  induction N using Nat.recOnMul with
  | zero => omega
  | one => exact absurd ((Ideal.eq_top_iff_one _).2 (by simpa using m)) hP.ne_top
  | prime p hp => exact ⟨p, ⟨hp, dvd_rfl⟩, m⟩
  | mul a b ha hb =>
    have a0 : 0 < a := Nat.pos_of_ne_zero fun e => by simp [e] at h0
    have b0 : 0 < b := Nat.pos_of_ne_zero fun e => by simp [e] at h0
    rw [Nat.cast_mul] at m
    rcases this.mem_or_mem m with m | m
    · obtain ⟨q, ⟨q1, q2⟩, q3⟩ := ha a0 m
      exact ⟨q, ⟨q1, q2.mul_right b⟩, q3⟩
    · obtain ⟨q, ⟨q1, q2⟩, q3⟩ := hb b0 m
      exact ⟨q, ⟨q1, q2.mul_left a⟩, q3⟩
end DworkFamily.Q.LabelSumCharacterExistence

end
end
