import Functoriality.SmallRank.AutomorphicForms.UnitaryU22.SiegelParabolic
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_ord mem_completionUnits_iff_valued completion_valued_eq_exp_neg_ord₂ completion_ord_mul completion_ord_zpow completion_ord_eq_iff)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

theorem res_int (hl : l.Prime) (hq : Nat.card (𝓞 F ⧸ w.asIdeal) = l) (x : 𝓞 F ⧸ w.asIdeal) :
    ∃ n : ℤ, x = n := by
  have fin : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hq]; exact hl.ne_zero)
  have : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  have h1 : addOrderOf (1 : 𝓞 F ⧸ w.asIdeal) = l := by
    have hd := addOrderOf_dvd_natCard (1 : 𝓞 F ⧸ w.asIdeal)
    rw [hq] at hd
    rcases (Nat.dvd_prime hl).1 hd with h | h
    · exact absurd (AddMonoid.addOrderOf_eq_one_iff.1 h) one_ne_zero
    · exact h
  have h2 : AddSubgroup.zmultiples (1 : 𝓞 F ⧸ w.asIdeal) = ⊤ := by
    rw [← AddSubgroup.card_eq_iff_eq_top, Nat.card_zmultiples, h1, hq]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (h2 ▸ AddSubgroup.mem_top x)
  exact ⟨k, by rw [← hk, zsmul_one]⟩

theorem lt_one_iff {γ : ℤᵐ⁰} : γ < 1 ↔ γ ≤ exp (-1 : ℤ) := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [zero_lt_iff]
  · rw [← exp_log h, ← exp_zero, exp_lt_exp, exp_le_exp]; omega

theorem approx1 (hl : l.Prime) (hq : Nat.card (𝓞 F ⧸ w.asIdeal) = l) {z : FinitePlaceCompletion w} (hz : Valued.v z ≤ 1) :
    ∃ n : ℤ, Valued.v (z - n) ≤ exp (-1 : ℤ) := by
  have hc : IsClosed {x : FinitePlaceCompletion w | exp (-1 : ℤ) < Valued.v (z - x)} := by
    have := ((WeilDeligneTheory.F.open_le w (-1)).preimage (continuous_sub_left z)).isClosed_compl
    convert this using 1
    ext x; simp [not_le]
  by_contra hn
  push Not at hn
  have key := WeilDeligneTheory.F.int_dense hc (fun a => ?_) hz
  · simp at key
  obtain ⟨n, hn'⟩ := res_int hl hq (Ideal.Quotient.mk _ a)
  have hmem : a - n ∈ w.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hn']; simp
  have h1 : Valued.v (algebraMap F (FinitePlaceCompletion w) ((a : F) - n)) < 1 := by
    rw [WeilDeligneTheory.F.val_alg]
    have := (w.valuation_lt_one_iff_mem (K := F) (a - n)).2 hmem
    simpa using this
  show exp (-1 : ℤ) < Valued.v (z - algebraMap F _ a)
  by_contra h2
  push Not at h2
  have h3 := hn n
  have e : z - (n : FinitePlaceCompletion w) = (z - algebraMap F _ a) + algebraMap F (FinitePlaceCompletion w) ((a : F) - n) := by
    simp
  rw [e] at h3
  exact absurd h3 (not_lt.2 (Valuation.map_add_le _ h2 (lt_one_iff.1 h1)))

structure Dg (l : ℕ) (w : Pl F) : Prop where
  prime : l.Prime
  card : Nat.card (𝓞 F ⧸ w.asIdeal) = l
  val : Valued.v (l : FinitePlaceCompletion w) = exp (-1 : ℤ)

theorem v_pow (h : Dg l w) (m : ℕ) : Valued.v ((l : FinitePlaceCompletion w) ^ m) = exp (-(m : ℤ)) := by
  rw [map_pow, h.val, ← exp_nsmul]; congr 1; simp

theorem l_ne (h : Dg l w) : (l : FinitePlaceCompletion w) ≠ 0 := fun e => by
  have := h.val; rw [e, map_zero] at this; exact exp_ne_zero this.symm

theorem v_int_le (k : ℤ) : Valued.v (k : FinitePlaceCompletion w) ≤ 1 :=
  WeilDeligneTheory.F.int_le (by simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ (FinitePlaceCompletion w) k)))

theorem approx (h : Dg l w) (m : ℕ) {y : FinitePlaceCompletion w} (hy : Valued.v y ≤ 1) :
    ∃ n : ℤ, Valued.v (y - n) ≤ exp (-(m : ℤ)) := by
  induction m with
  | zero => exact ⟨0, by simpa using hy⟩
  | succ m ih =>
    obtain ⟨n, hn⟩ := ih
    have hz : Valued.v ((y - n) / (l : FinitePlaceCompletion w) ^ m) ≤ 1 := by
      rw [map_div₀, v_pow h]
      exact div_le_one_of_le₀ hn zero_le
    obtain ⟨k, hk⟩ := approx1 h.prime h.card hz
    refine ⟨n + l ^ m * k, ?_⟩
    have e : y - ((n + l ^ m * k : ℤ) : FinitePlaceCompletion w) = (l : FinitePlaceCompletion w) ^ m * ((y - n) / (l : FinitePlaceCompletion w) ^ m - k) := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ (l_ne h))]; push_cast; ring
    rw [e, map_mul, v_pow h]
    calc exp (-(m : ℤ)) * Valued.v ((y - n) / (l : FinitePlaceCompletion w) ^ m - k) ≤ exp (-(m : ℤ)) * exp (-1 : ℤ) :=
          by gcongr
      _ = exp (-((m + 1 : ℕ) : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring

theorem mem_of_v {k : ℤ} (hk : Valued.v (k : FinitePlaceCompletion w) < 1) : (k : 𝓞 F) ∈ w.asIdeal := by
  have := (w.valuation_lt_one_iff_mem (K := F) (k : 𝓞 F)).1
  apply this
  rw [← WeilDeligneTheory.F.val_alg]; simpa using hk

theorem dvd_of_v (h : Dg l w) {m : ℕ} : ∀ {k : ℤ}, Valued.v (k : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) → (l : ℤ) ^ m ∣ k := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    have hlt : Valued.v (k : FinitePlaceCompletion w) < 1 := hk.trans_lt (by rw [← exp_zero, exp_lt_exp]; omega)
    have hkw := mem_of_v hlt
    have hlw : ((l : ℤ) : 𝓞 F) ∈ w.asIdeal := mem_of_v (by
      rw [Int.cast_natCast, h.val, ← exp_zero, exp_lt_exp]; omega)
    have hd : (l : ℤ) ∣ k := by
      by_contra hn
      have hc : IsCoprime k (l : ℤ) :=
        ((Nat.prime_iff_prime_int.mp h.prime).coprime_iff_not_dvd.2 hn).symm
      obtain ⟨a, b, e⟩ := hc
      have : (1 : 𝓞 F) ∈ w.asIdeal := by
        have := w.asIdeal.add_mem (w.asIdeal.mul_mem_left (a : 𝓞 F) hkw) (w.asIdeal.mul_mem_left (b : 𝓞 F) hlw)
        rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, e, Int.cast_one] at this; exact this
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)
    obtain ⟨k', rfl⟩ := hd
    have : Valued.v (k' : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) := by
      have e : Valued.v ((l * k' : ℤ) : FinitePlaceCompletion w) = exp (-1 : ℤ) * Valued.v (k' : FinitePlaceCompletion w) := by
        push_cast; rw [map_mul, h.val]
      rw [e] at hk
      calc Valued.v (k' : FinitePlaceCompletion w) = exp (1 : ℤ) * (exp (-1 : ℤ) * Valued.v (k' : FinitePlaceCompletion w)) := by
            rw [← mul_assoc, ← exp_add]; simp
        _ ≤ exp (1 : ℤ) * exp (-((m + 1 : ℕ) : ℤ)) := by gcongr
        _ = exp (-(m : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring
    rw [pow_succ, mul_comm ((l : ℤ) ^ m)]
    exact mul_dvd_mul_left _ (ih this)
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_ord mem_completionUnits_iff_valued completion_valued_eq_exp_neg_ord₂ completion_ord_mul completion_ord_zpow completion_ord_eq_iff)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

def rdZ (h : Dg l w) (m : ℕ) (y : FinitePlaceCompletion w) : ZMod (l ^ m) :=
  if hy : Valued.v y ≤ 1 then ((approx h m hy).choose : ZMod (l ^ m)) else 0

theorem rdZ_eq_of_valued_sub_le (h : Dg l w) {m : ℕ} {y : FinitePlaceCompletion w} {n : ℤ} (hn : Valued.v (y - n) ≤ exp (-(m : ℤ))) :
    rdZ h m y = n := by
  have hy : Valued.v y ≤ 1 := by
    have := Valuation.map_add_le Valued.v (hn.trans (by rw [← exp_zero, exp_le_exp]; omega))
      (v_int_le (w := w) n)
    simpa using this
  rw [rdZ, dif_pos hy]
  have h0 := (approx h m hy).choose_spec
  set n₀ := (approx h m hy).choose
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have : Valued.v (((n - n₀ : ℤ)) : FinitePlaceCompletion w) ≤ exp (-(m : ℤ)) := by
    have e : ((n - n₀ : ℤ) : FinitePlaceCompletion w) = (y - n₀) - (y - n) := by push_cast; ring
    rw [e]; exact (Valuation.map_sub _ _ _).trans (max_le h0 hn)
  exact_mod_cast dvd_of_v h this

def rdM (h : Dg l w) (m : ℕ) : CompletionUnits w →* ZMod (l ^ m) where
  toFun a := rdZ h m ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
  map_one' := by
    show rdZ h m ((1 : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) = 1
    rw [← Int.cast_one (R := ZMod (l ^ m))]
    exact rdZ_eq_of_valued_sub_le h (by simp)
  map_mul' a b := by
    obtain ⟨na, ha⟩ := approx h m (mem_completionUnits_iff_valued.1 a.2).le
    obtain ⟨nb, hb⟩ := approx h m (mem_completionUnits_iff_valued.1 b.2).le
    show rdZ h m (((a : (FinitePlaceCompletion w)ˣ) * (b : (FinitePlaceCompletion w)ˣ) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) =
      rdZ h m ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) * rdZ h m ((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w)
    rw [rdZ_eq_of_valued_sub_le h ha, rdZ_eq_of_valued_sub_le h hb, ← Int.cast_mul]
    refine rdZ_eq_of_valued_sub_le h ?_
    have e : ((((a : (FinitePlaceCompletion w)ˣ) * (b : (FinitePlaceCompletion w)ˣ) : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - ((na * nb : ℤ) : FinitePlaceCompletion w)) =
        ((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) * (((b : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - nb) + (nb : FinitePlaceCompletion w) * (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) := by
      push_cast; ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mem_completionUnits_iff_valued.1 a.2, one_mul]; exact hb
    · rw [map_mul]
      calc Valued.v (nb : FinitePlaceCompletion w) * Valued.v (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) ≤ 1 * Valued.v (((a : (FinitePlaceCompletion w)ˣ) : FinitePlaceCompletion w) - na) := by
            gcongr; exact v_int_le nb
        _ ≤ _ := by rw [one_mul]; exact ha

def unitReductionModPow (h : Dg l w) (m : ℕ) : CompletionUnits w →* (ZMod (l ^ m))ˣ := (rdM h m).toHomUnits

def lu (h : Dg l w) : (FinitePlaceCompletion w)ˣ := Units.mk0 (l : FinitePlaceCompletion w) (l_ne h)
theorem od_lu_eq_one (h : Dg l w) : od (lu h) = 1 := completion_ord_eq_iff.2 (by simpa [lu] using h.val)

def up (h : Dg l w) : (FinitePlaceCompletion w)ˣ →* CompletionUnits w where
  toFun a := ⟨a * lu h ^ (-od a), WeilDeligneTheory.F.split (od_lu_eq_one h) a⟩
  map_one' := Subtype.ext (by show (1 : (FinitePlaceCompletion w)ˣ) * lu h ^ (-od 1) = 1; simp [od])
  map_mul' a b := Subtype.ext (by
    show a * b * lu h ^ (-od (a * b)) = a * lu h ^ (-od a) * (b * lu h ^ (-od b))
    rw [completion_ord_mul, neg_add, zpow_add]; exact mul_mul_mul_comm _ _ _ _)

def cl (h : Dg l w) (m : ℕ) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ := ((unitReductionModPow h m).comp (up h))⁻¹

theorem coprime_q (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) : Nat.Coprime (Ideal.absNorm w.asIdeal) l := by
  haveI := w.isMaximal
  letI : Field (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.field _
  have hne : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have hc : Ideal.absNorm w.asIdeal = Nat.card (𝓞 F ⧸ w.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  haveI : Finite (𝓞 F ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (hc ▸ hne)
  letI := Fintype.ofFinite (𝓞 F ⧸ w.asIdeal)
  obtain ⟨p, hp⟩ := CharP.exists (𝓞 F ⧸ w.asIdeal)
  have hpp : p.Prime := CharP.char_is_prime (𝓞 F ⧸ w.asIdeal) p
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 F ⧸ w.asIdeal) p
  rw [hc, Nat.card_eq_fintype_card, hn]
  refine Nat.Coprime.pow_left _ ((Nat.coprime_primes hpp hl).2 fun e => h ?_)
  subst e
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]; exact CharP.cast_eq_zero _ _

def qU (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) : (ZMod (l ^ m))ˣ :=
  ZMod.unitOfCoprime _ ((coprime_q hl h).pow_right m)

def cq (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ where
  toFun a := qU hl h m ^ od a
  map_one' := by simp [od]
  map_mul' a b := by rw [completion_ord_mul, zpow_add]

theorem cq_eq_one_of_valued_eq_one (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ}
    (hy : Valued.v (y : FinitePlaceCompletion w) = 1) : cq hl h m y = 1 := by
  have : od y = 0 := completion_ord_eq_iff.2 (by simpa using hy)
  show qU hl h m ^ od y = 1
  rw [this, zpow_zero]

theorem cq_eq_absNorm_of_od_eq_one (hl : l.Prime) (h : (l : 𝓞 F) ∉ w.asIdeal) (m : ℕ) {y : (FinitePlaceCompletion w)ˣ} (hy : od y = 1) :
    ((cq hl h m y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = (Ideal.absNorm w.asIdeal : ZMod (l ^ m)) := by
  show ((qU hl h m ^ od y : (ZMod (l ^ m))ˣ) : ZMod (l ^ m)) = _
  rw [hy, zpow_one]; rfl
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion)
open scoped Classical
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ} {w : Pl F}

theorem fib_pos [IsTotallyComplex F] {a : F} (ha : a ≠ 0) (v : InfinitePlace F) :
    ∃ r : ℝ, 0 < r ∧ ∏ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v), φ a = r := by
  set φ₀ := v.embedding with hφ
  have hm : InfinitePlace.mk φ₀ = v := InfinitePlace.mk_embedding v
  have hne : ComplexEmbedding.conjugate φ₀ ≠ φ₀ := fun e =>
    (InfinitePlace.isComplex_iff.1 (IsTotallyComplex.isComplex v)) e
  have hf : Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = v) = {φ₀, ComplexEmbedding.conjugate φ₀} := by
    ext φ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    rw [← hm, InfinitePlace.mk_eq_iff]
    constructor
    · rintro (e | e)
      · exact .inl e
      · exact .inr (by rw [← e]; exact (star_star φ).symm)
    · rintro (e | e)
      · exact .inl e
      · exact .inr (by rw [e]; exact star_star φ₀)
  have h0 : φ₀ a ≠ 0 := (map_ne_zero _).2 ha
  refine ⟨Complex.normSq (φ₀ a), Complex.normSq_pos.2 h0, ?_⟩
  rw [hf, Finset.prod_pair hne.symm, ComplexEmbedding.conjugate_coe_eq, Complex.mul_conj]

theorem norm_pos' [IsTotallyComplex F] {a : F} (ha : a ≠ 0) : 0 < Algebra.norm ℚ a := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ a
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun f : F →+* ℂ => f a) (fun φ => φ a)
    (fun _ => by simp [RingHom.equivRatAlgHom_apply]),
    ← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ : F →+* ℂ => φ a)] at h
  choose r r0 hr using fib_pos (F := F) ha
  simp only [hr] at h
  have h2 : ((Algebra.norm ℚ a : ℚ) : ℝ) = ∏ v, r v := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod, ← h]; simp
  have : (0 : ℝ) < ((Algebra.norm ℚ a : ℚ) : ℝ) := h2 ▸ Finset.prod_pos fun v _ => r0 v
  exact_mod_cast this

def cnt (w : Pl F) (b : 𝓞 F) : ℕ := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {b})).factors

theorem span_ne {b : 𝓞 F} (hb : b ≠ 0) : Ideal.span {b} ≠ (0 : Ideal (𝓞 F)) := by
  simpa using hb

theorem cnt_fin {b : 𝓞 F} (hb : b ≠ 0) : {w : Pl F | cnt w b ≠ 0}.Finite := by
  refine (Ideal.hasFiniteMulSupport (span_ne hb)).subset fun w hw => ?_
  show w.maxPowDividing _ ≠ 1
  intro e
  have h1 : w.asIdeal ^ cnt w b ≤ w.asIdeal := Ideal.pow_le_self hw
  rw [show w.asIdeal ^ cnt w b = 1 from e, Ideal.one_eq_top, top_le_iff] at h1
  exact w.isPrime.ne_top h1

theorem abs_norm_eq {b : 𝓞 F} (hb : b ≠ 0) :
    (Algebra.norm ℤ b).natAbs = ∏ᶠ w : Pl F, Ideal.absNorm w.asIdeal ^ cnt w b := by
  rw [← Ideal.absNorm_span_singleton b]
  conv_lhs => rw [← Ideal.finprod_heightOneSpectrum_factorization (span_ne hb)]
  rw [map_finprod _ (Ideal.hasFiniteMulSupport (span_ne hb))]
  refine finprod_congr fun w => ?_
  simp [HeightOneSpectrum.maxPowDividing, map_pow, cnt]

theorem v_b {b : 𝓞 F} (hb : b ≠ 0) : Valued.v (algebraMap F (FinitePlaceCompletion w) b) = exp (-(cnt w b : ℤ)) := by
  rw [WeilDeligneTheory.F.val_alg, HeightOneSpectrum.valuation_of_algebraMap, w.intValuation_if_neg hb]; rfl
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {l : ℕ} [Fact l.Prime]

abbrev IntegralClosureModPow (l m : ℕ) [Fact l.Prime] : Type := Ol l ⧸ Ideal.span {(l : Ol l) ^ m}

theorem v_l_lt : Valued.v (l : Ql l) < 1 := by
  rw [PadicAlgCl.valuation_p]
  have h1 : (1 : NNReal) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  rw [one_div]; exact inv_lt_one_of_one_lt₀ h1

theorem valued_coe_integer_le_one (r : Ol l) : Valued.v (r : Ql l) ≤ 1 := r.2

theorem pow_surjective_units_integralClosureModPow (m n : ℕ) (hn : n ≠ 0) : Function.Surjective fun a : (IntegralClosureModPow l m)ˣ => a ^ n := by
  intro a
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (IntegralClosureModPow l 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    exact ⟨a, Subsingleton.elim _ _⟩
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (a : IntegralClosureModPow l m)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective ((a⁻¹ : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m)
  have h1 : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (r * s) = 1 := by
    rw [map_mul, hr, hs]; simp
  have h2 : r * s - 1 ∈ Ideal.span {(l : Ol l) ^ m} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1, map_one, sub_self]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
  have e : ((r : Ql l)) * s = 1 + t * (l : Ql l) ^ m := by
    have := congrArg (fun x : Ol l => (x : Ql l)) ht
    push_cast at this
    linear_combination (-1 : Ql l) * this
  have hx : Valued.v ((t : Ql l) * (l : Ql l) ^ m) < 1 := by
    rw [map_mul, map_pow]
    calc Valued.v (t : Ql l) * Valued.v (l : Ql l) ^ m ≤ 1 * Valued.v (l : Ql l) ^ m := by
          gcongr; exact valued_coe_integer_le_one t
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le v_l_lt hm.ne'
  have hv1 : Valued.v (r : Ql l) * Valued.v (s : Ql l) = 1 := by
    rw [← map_mul, e]; exact Valuation.map_one_add_of_lt _ hx
  have hv : Valued.v (r : Ql l) = 1 := le_antisymm (valued_coe_integer_le_one r) (by
    calc (1 : NNReal) = Valued.v (r : Ql l) * Valued.v (s : Ql l) := hv1.symm
      _ ≤ Valued.v (r : Ql l) * 1 := by gcongr; exact valued_coe_integer_le_one s
      _ = _ := mul_one _)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (r : Ql l) (Nat.pos_of_ne_zero hn)
  have hzv : Valued.v z = 1 := by
    have : Valued.v z ^ n = 1 := by rw [← map_pow, hz, hv]
    exact (pow_eq_one_iff_of_nonneg zero_le hn).1 this
  let zz : Ol l := ⟨z, hzv.le⟩
  have hzz : zz ^ n = r := Subtype.ext (by simpa [zz] using hz)
  have hu : (Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) zz) ^ n = a := by
    rw [← map_pow, hzz, hr]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) zz) :=
    (isUnit_pow_iff hn).1 (hu ▸ a.isUnit)
  obtain ⟨b, hb⟩ := hunit
  exact ⟨b, Units.ext (by simpa [hb] using hu)⟩

def zHom {A : Type} [CommRing A] {l m : ℕ} (h : (l : A) ^ m = 0) : ZMod (l ^ m) →+* A :=
  (Ideal.Quotient.lift (Ideal.span {((l ^ m : ℕ) : ℤ)}) (Int.castRingHom A) (fun a ha => by
    obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha
    simp [h])).comp (Int.quotientSpanNatEquivZMod (l ^ m)).symm.toRingHom

theorem prime_pow_eq_zero_integralClosureModPow (m : ℕ) : (l : IntegralClosureModPow l m) ^ m = 0 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ((l : Ol l) ^ m))
  rw [map_pow, map_natCast] at h
  exact h

def lf {m : ℕ} (d : (IntegralClosureModPow l m)ˣ) : Ol l := (Ideal.Quotient.mk_surjective (d : IntegralClosureModPow l m)).choose
theorem quotient_mk_lf {m : ℕ} (d : (IntegralClosureModPow l m)ˣ) : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (lf d) = d :=
  (Ideal.Quotient.mk_surjective (d : IntegralClosureModPow l m)).choose_spec

def integersInclusion₃ (E : Cf l) : OE E →+* Ol l := Subring.inclusion (T := (Ol l).toSubring) inf_le_right

theorem key_cong {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] {m : ℕ} (hA : (l : A) ^ m = 0) {r r' : OE E}
    (h : Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (integersInclusion₃ E r) = Ideal.Quotient.mk _ (integersInclusion₃ E r')) :
    algebraMap (OE E) A r = algebraMap (OE E) A r' := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 h)
  have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have e : (t : Ql l) * (l : Ql l) ^ m = (r : Ql l) - r' := by
    have := congrArg (fun x : Ol l => (x : Ql l)) ht
    push_cast at this
    exact this
  have hE : (t : Ql l) ∈ E := by
    have e2 : (t : Ql l) = ((r : Ql l) - r') / (l : Ql l) ^ m := by
      rw [← e, mul_div_cancel_right₀ _ (pow_ne_zero _ l0)]
    rw [e2]
    exact E.div_mem (E.sub_mem (Subring.mem_inf.1 r.2).1 (Subring.mem_inf.1 r'.2).1)
      (pow_mem (natCast_mem E l) m)
  let t' : OE E := ⟨t, Subring.mem_inf.2 ⟨hE, t.2⟩⟩
  have e3 : r = r' + t' * (l : OE E) ^ m := Subtype.ext (by
    show (r : Ql l) = r' + t * (l : Ql l) ^ m
    rw [e]; ring)
  rw [e3, map_add, map_mul, map_pow, map_natCast, hA, mul_zero, add_zero]

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {m : ℕ}

theorem rc_of {E : Cf l} {A : Type} [CommRing A] [Algebra (OE E) A] (hA : (l : A) ^ m = 0)
    (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (IntegralClosureModPow l m)ˣ) (ho : IsOpen (μ.ker : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ))
    (ht : ∀ a : Fˣ, μ (AutomorphicRepresentationsGL.principalIdele₂ F a).2 = 1) (hE : ∀ x, (lf (μ x) : Ql l) ∈ E) :
    ∃ ψ : LocalGlobalTorsion.RC F A, (∀ a, ∃ o : OE E, (ψ.η a : A) = algebraMap _ _ o) ∧ (∀ x, μ x = 1 → ψ.η x = 1) ∧
      ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → (ψ.η x : A) = k := by
  let g : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ → OE E := fun x => ⟨lf (μ x), Subring.mem_inf.2 ⟨hE x, (lf (μ x)).2⟩⟩
  have hg : ∀ x, Ideal.Quotient.mk (Ideal.span {(l : Ol l) ^ m}) (integersInclusion₃ E (g x)) = ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) :=
    fun x => quotient_mk_lf (μ x)
  have hk : ∀ x (k : ℤ), ((μ x : (IntegralClosureModPow l m)ˣ) : IntegralClosureModPow l m) = (k : IntegralClosureModPow l m) → algebraMap (OE E) A (g x) = k := fun x k e => by
    rw [← map_intCast (algebraMap (OE E) A)]
    refine key_cong hA ?_
    rw [hg, e, map_intCast, map_intCast]
  have h1 : ∀ x, μ x = 1 → algebraMap (OE E) A (g x) = 1 := fun x e => by
    have := hk x 1 (by rw [e]; simp)
    simpa using this
  let f : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* A :=
    { toFun := fun x => algebraMap (OE E) A (g x)
      map_one' := h1 1 (map_one μ)
      map_mul' := fun x y => by
        rw [← map_mul]
        refine key_cong hA ?_
        rw [hg, map_mul, Units.val_mul, map_mul, map_mul, hg, hg] }
  have hker : ∀ x, μ x = 1 → f.toHomUnits x = 1 := fun x e => Units.ext (by
    rw [MonoidHom.coe_toHomUnits]; exact h1 x e)
  refine ⟨⟨f.toHomUnits, Subgroup.isOpen_mono (fun x hx => MonoidHom.mem_ker.2 (hker x (MonoidHom.mem_ker.1 hx))) ho,
    fun a => hker _ (ht a)⟩, fun a => ⟨g a, MonoidHom.coe_toHomUnits f a⟩, hker, fun x k e => ?_⟩
  exact (MonoidHom.coe_toHomUnits f x).trans (hk x k e)
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ Ex PlacesOverHom exT isContinuousExtension_placesOverHom mem_placesOverHom)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def vOf (hl : l.Prime) : Pl ℚ where
  asIdeal := (Ideal.span {(l : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ)
  isPrime := by
    have := (Ideal.span_singleton_prime (by exact_mod_cast hl.ne_zero)).2 (Nat.prime_iff_prime_int.mp hl)
    exact Ideal.comap_isPrime _ _
  ne_bot := fun e => by
    have h1 : (l : 𝓞 ℚ) ∈ (Ideal.span {(l : ℤ)}).comap (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) := by
      rw [Ideal.mem_comap, Ideal.mem_span_singleton]; simp
    rw [e, Ideal.mem_bot] at h1
    exact hl.ne_zero (by exact_mod_cast h1)

theorem mem_vOf (hl : l.Prime) {x : 𝓞 ℚ} : x ∈ (vOf hl).asIdeal ↔ (l : ℤ) ∣ Rat.ringOfIntegersEquiv x := by
  show (Rat.ringOfIntegersEquiv : 𝓞 ℚ →+* ℤ) x ∈ Ideal.span {(l : ℤ)} ↔ _
  rw [Ideal.mem_span_singleton]; rfl

theorem map_e (x : 𝓞 ℚ) : RingOfIntegers.mapRingHom (algebraMap ℚ F) x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 F) := by
  obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
  simp [map_intCast]

theorem ov_iff_mem_asIdeal (hl : l.Prime) {w : Pl F} : PlaceLiesOverAlong₂ (algebraMap ℚ F) (vOf hl) w ↔ (l : 𝓞 F) ∈ w.asIdeal := by
  constructor
  · intro h
    have h1 : (l : 𝓞 ℚ) ∈ (vOf hl).asIdeal := (mem_vOf hl).2 (by simp)
    rw [← h, Ideal.mem_comap, map_natCast] at h1
    exact h1
  · intro h
    ext x
    rw [Ideal.mem_comap, mem_vOf, map_e]
    constructor
    · intro hx
      by_contra hn
      obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd.2 hn
      have h1 : (1 : 𝓞 F) ∈ w.asIdeal := by
        have h2 := w.asIdeal.add_mem (w.asIdeal.mul_mem_left (a : 𝓞 F) h) (w.asIdeal.mul_mem_left (b : 𝓞 F) hx)
        have e' := congrArg (Int.cast : ℤ → 𝓞 F) e
        push_cast at e'; rwa [e'] at h2
      exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    · rintro ⟨k, hk⟩
      rw [hk]; push_cast; exact w.asIdeal.mul_mem_right _ h

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w)
include hS
end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ Ex PlacesOverHom exT isContinuousExtension_placesOverHom mem_placesOverHom)
open scoped Classical
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def PrimeToLNorm (l : ℕ) (b : 𝓞 F) : ℕ :=
  ∏ᶠ w : Pl F, if (l : 𝓞 F) ∈ w.asIdeal then 1 else Ideal.absNorm w.asIdeal ^ cnt w b

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w)
include hS

end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlaceLiesOverAlong₂ PlacesOverHom exT mem_placesOverHom od CompletionUnits PrincipalUnits₅ mem_completionUnits_iff_valued completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ isOpen_unitIdeles io continuous_ideleComponent)
open scoped Classical
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

def CongruenceUnitIdeles₂ (T : Finset (Pl F)) (n : ℤ) : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ := UnitIdeles₂ F ⊓ ⨅ w : T, (PrincipalUnits₅ w.1 n).comap (evJ w.1)

theorem isOpen_congruenceUnitIdeles (T : Finset (Pl F)) (n : ℤ) : IsOpen (CongruenceUnitIdeles₂ T n : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) := by
  simp only [CongruenceUnitIdeles₂, Subgroup.coe_inf, Subgroup.coe_iInf]
  exact isOpen_unitIdeles.inter (isOpen_iInter_of_finite fun p => (WeilDeligneTheory.F.isOpen_principalUnits₃ _ _).preimage (continuous_ideleComponent _))

theorem valued_of_mem_congruenceUnitIdeles {T : Finset (Pl F)} {n : ℤ} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (hx : x ∈ CongruenceUnitIdeles₂ T n) :
    (∀ w : Pl F, Valued.v (x.val w) = 1) ∧ ∀ w ∈ T, Valued.v (x.val w - 1) ≤ exp n := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hx
  refine ⟨mem_unitIdeles_iff₃.1 h1, fun w hw => ?_⟩
  have := (Subgroup.mem_iInf.1 h2 ⟨w, hw⟩).2
  rwa [coe_ideleComponent] at this

theorem ideleEval_localInclusion_self (w : Pl F) (y : (FinitePlaceCompletion w)ˣ) : evJ w (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = y :=
  Units.ext (by rw [coe_ideleComponent]; exact AutomorphicRepresentationsGL.ev_update_self w 1 y.val)

theorem evJ_jI_of_ne {u w : Pl F} (hu : u ≠ w) (y : (FinitePlaceCompletion w)ˣ) : evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 :=
  Units.ext (by
    rw [coe_ideleComponent]
    show AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w 1 y.val) = 1
    rw [AutomorphicRepresentationsGL.ev_update_ne hu, map_one])

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ)

def cw (w : Pl F) : (FinitePlaceCompletion w)ˣ →* (ZMod (l ^ m))ˣ :=
  if h : (l : 𝓞 F) ∈ w.asIdeal then cl (hS w h) m else cq hl h m

theorem cw_eq_cq_of_not_mem {w : Pl F} (h : (l : 𝓞 F) ∉ w.asIdeal) : cw hl hS m w = cq hl h m := dif_neg h

include hl in
theorem finite_places_above_prime : {w : Pl F | (l : 𝓞 F) ∈ w.asIdeal}.Finite :=
  (PlacesOverHom (algebraMap ℚ F) (vOf hl)).finite_toSet.subset fun w h => mem_placesOverHom.2 ((ov_iff_mem_asIdeal hl).2 h)

theorem supp_fin (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) : (Function.mulSupport fun w : Pl F => cw hl hS m w (evJ w x)).Finite := by
  refine ((finite_places_above_prime hl).union (Filter.eventually_cofinite.1
    (FiniteAdeleRing.isUnit_iff.1 x.isUnit).2)).subset fun w hw => ?_
  by_contra hn
  simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at hn
  apply hw
  show cw hl hS m w (evJ w x) = 1
  rw [cw_eq_cq_of_not_mem hl hS m hn.1]
  exact cq_eq_one_of_valued_eq_one hl hn.1 m (by rw [coe_ideleComponent]; exact hn.2)

end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlacesOverHom mem_placesOverHom od PrincipalUnits₅)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent UnitIdeles₂ mem_unitIdeles_iff₃ io)
open scoped Classical
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {F : Type} [Field F] [NumberField F] {l : ℕ}

theorem mem_Bo_of_valued {T : Finset (Pl F)} {n : ℤ} {x : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ} (h1 : ∀ w : Pl F, Valued.v (x.val w) = 1)
    (h2 : ∀ w ∈ T, Valued.v (x.val w - 1) ≤ exp n) : x ∈ CongruenceUnitIdeles₂ T n :=
  Subgroup.mem_inf.2 ⟨mem_unitIdeles_iff₃.2 h1, Subgroup.mem_iInf.2 fun w =>
    ⟨by rw [coe_ideleComponent]; exact h1 w, by rw [coe_ideleComponent]; exact h2 w.1 w.2⟩⟩

theorem fin_range {G : Type} [CommGroup G] (μ : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* G) {B : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ}
    (hB : IsOpen (B : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)) (h1 : ∀ b ∈ B, μ b = 1) (h2 : ∀ a : Fˣ, μ (io F a) = 1) : Finite μ.range := by
  let W : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := B.comap (MonoidHom.snd _ _)
  let Z : Subgroup (AutomorphicRepresentationsGL.IdeleGroup₃ F) := (WeilDeligneTheory.principalIdele₄ F).range ⊔ W
  have hW : IsOpen (W : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := hB.preimage continuous_snd
  have hZ : IsOpen (Z : Set (AutomorphicRepresentationsGL.IdeleGroup₃ F)) := Subgroup.isOpen_mono le_sup_right hW
  have hf : Z.FiniteIndex := (ClassFieldsTheory.openSub F Z hZ).2.2.1 le_sup_left
  have h := Subgroup.relIndex_comap_ne_zero (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) (J := Z) (K := ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact hf.index_ne_zero)
  rw [Subgroup.comap_top, Subgroup.relIndex_top_right] at h
  haveI : (Z.comap (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ)).FiniteIndex := ⟨h⟩
  have hle : Z.comap (MonoidHom.inr ((AutomorphicRepresentationsGL.RP F → ℝˣ) × (AutomorphicRepresentationsGL.CP F → ℂˣ)) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ) ≤ μ.ker := fun y hy => by
    obtain ⟨a, ⟨ξ, rfl⟩, b, hb, hab⟩ := Subgroup.mem_sup.1 hy
    have h2' : io F ξ * b.2 = y := congrArg Prod.snd hab
    rw [MonoidHom.mem_ker, ← h2', map_mul, h2 ξ, one_mul]
    exact h1 b.2 hb
  haveI : μ.ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange μ).toEquiv

theorem pow_K (hl : l.Prime) (m : ℕ) (z : (ZMod (l ^ m))ˣ) : z ^ (l ^ m * (l - 1)) = 1 := by
  haveI : NeZero (l ^ m) := ⟨pow_ne_zero _ hl.ne_zero⟩
  have hc : Nat.card (ZMod (l ^ m))ˣ ∣ l ^ m * (l - 1) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [Nat.totient_prime_pow hl hm]
      exact mul_dvd_mul (pow_dvd_pow _ (Nat.sub_le _ _)) dvd_rfl
  obtain ⟨c, hc⟩ := hc
  rw [hc, pow_mul, pow_card_eq_one', one_pow]

theorem unit_of_val {a : Fˣ} (h : ∀ w : Pl F, w.valuation F (a : F) = 1) : ∃ ε : (𝓞 F)ˣ, ((ε : 𝓞 F) : F) = a := by
  obtain ⟨e₁, h₁⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F (a : F) fun w => (h w).le
  obtain ⟨e₂, h₂⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F ((a : F)⁻¹) fun w => by
    rw [map_inv₀, h w, inv_one]
  have e : e₁ * e₂ = 1 := RingOfIntegers.ext (by
    show algebraMap (𝓞 F) F (e₁ * e₂) = 1
    rw [map_mul, h₁, h₂]; exact mul_inv_cancel₀ a.ne_zero)
  exact ⟨⟨e₁, e₂, e, by rw [mul_comm]; exact e⟩, h₁⟩

variable (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ)

def prodSqLocalChar (T : Finset (Pl F)) : (AutomorphicRepresentationsGL.FiniteAdeles₄ F)ˣ →* (ZMod (l ^ m))ˣ where
  toFun x := ∏ w ∈ T, cw hl hS m w (evJ w x) ^ 2
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, mul_pow]; exact Finset.prod_mul_distrib

def zmodUnitsToIntegralClosureModPow (l m : ℕ) [Fact l.Prime] : (ZMod (l ^ m))ˣ →* (IntegralClosureModPow l m)ˣ := Units.map (zHom (prime_pow_eq_zero_integralClosureModPow m)).toMonoidHom

end ArithmeticGroupCohomology.DegreeOneReductionModPower
end
end
section
open NumberField IsDedekindDomain WithZero LocalLiftingRing
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open WeilDeligneTheory.F (FinitePlaceCompletion PlacesOverHom mem_placesOverHom completion_ord_eq_iff)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (evJ coe_ideleComponent io)
open scoped Classical
noncomputable section
namespace ArithmeticGroupCohomology.DegreeOneReductionModPower
variable {l : ℕ} {F : CharactersWithLocalConditions.Fld} [NumberField F]

theorem v_one_of {w : Pl F} {y : FinitePlaceCompletion w} (h : Valued.v (y - 1) < 1) : Valued.v y = 1 := by
  have := Valuation.map_one_add_of_lt Valued.v h
  simpa using this

theorem jI_mem_congruenceUnitIdeles {X : Finset (Pl F)} {w : Pl F} {y : (FinitePlaceCompletion w)ˣ} (hy : Valued.v (y : FinitePlaceCompletion w) = 1)
    (hX : w ∈ X → Valued.v ((y : FinitePlaceCompletion w) - 1) ≤ exp (-1 : ℤ)) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 ∈ CongruenceUnitIdeles₂ X (-1) :=
  mem_Bo_of_valued (fun u => by
    rw [← coe_ideleComponent]
    by_cases e : u = w
    · subst e; rw [ideleEval_localInclusion_self]; exact hy
    · rw [evJ_jI_of_ne e]; simp) (fun u hu => by
    rw [← coe_ideleComponent]
    by_cases e : u = w
    · subst e; rw [ideleEval_localInclusion_self]; exact hX hu
    · rw [evJ_jI_of_ne e]; simp)

theorem chi_j_ne (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ) {T : Finset (Pl F)} {w : Pl F} (hw : w ∉ T) (y : (FinitePlaceCompletion w)ˣ) : prodSqLocalChar hl hS m T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = 1 :=
  Finset.prod_eq_one fun u hu => by rw [evJ_jI_of_ne (ne_of_mem_of_not_mem hu hw), map_one, one_pow]

theorem chi_j_in (hl : l.Prime) (hS : ∀ w : Pl F, (l : 𝓞 F) ∈ w.asIdeal → Dg l w) (m : ℕ) {T : Finset (Pl F)} {w : Pl F} (hw : w ∈ T) (y : (FinitePlaceCompletion w)ˣ) :
    prodSqLocalChar hl hS m T (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2 = cw hl hS m w y ^ 2 := by
  show ∏ u ∈ T, cw hl hS m u (evJ u (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w y).2) ^ 2 = _
  rw [Finset.prod_eq_single w (fun u _ hu => by rw [evJ_jI_of_ne hu, map_one, one_pow])
    (fun h => absurd hw h), ideleEval_localInclusion_self]

end ArithmeticGroupCohomology.DegreeOneReductionModPower

end
end
