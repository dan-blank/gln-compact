import ForMathlib.Compatibility02.Zeta
import ForMathlib.NumberField.Place.AbsoluteValue
import ForMathlib.Group.AbelianIndex
import ForMathlib.NumberField.Order
import ForMathlib.NumberField.Ideal.Count
import ForMathlib.Valuation.Congruence
later_mathlib

open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors

namespace NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ

namespace Divisor

noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun v => v.ord_one
  map_add' x y := Finsupp.ext fun v => v.ord_mul x.toMul.ne_zero y.toMul.ne_zero

variable {K} {I J : Ideal (𝓞 K)}

@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl

noncomputable def ofIdeal (I : Ideal (𝓞 K)) : Divisor K :=
  .ofSupportFinite (fun v => FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K))
    (FractionalIdeal.finite_factors _)

theorem ofIdeal_apply (I : Ideal (𝓞 K)) (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal I v = FractionalIdeal.count K v (I : FractionalIdeal (𝓞 K)⁰ K) := rfl

@[simp] theorem ofIdeal_top : ofIdeal (⊤ : Ideal (𝓞 K)) = 0 := by
  ext v
  simp [ofIdeal_apply, FractionalIdeal.count_one]

@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, FractionalIdeal.count_maximal, Finsupp.single_apply]

theorem principal_eq_ofIdeal {x : Kˣ} {a : 𝓞 K} (eq : (x : K) = a) :
    principal K (.ofMul x) = ofIdeal (span {a}) := by
  ext v
  rw [ofIdeal_apply, principal_apply, v.ord_eq_count x.ne_zero, eq,
    FractionalIdeal.coeIdeal_span_singleton]

section Sections

variable {a b : Divisor K} {x y : K} {𝔟 : FractionalIdeal (𝓞 K)⁰ K}

instance : Countable (Divisor K) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable
  have := (HeightOneSpectrum.asIdeal_injective (R := 𝓞 K)).countable
  inferInstance

noncomputable def degree : Divisor K →+ ℝ := Finsupp.liftAddHom fun v => zmultiplesHom _ v.logNorm

theorem degree_eq_log (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = a v) : degree a =
    Real.log 𝔟.absNorm := by
  have average := primeAverage_count ne
  rw [primeAverage_eq_sum (S := a.support) (by simp [eq]), div_left_inj₀ (mod_cast finrank_pos.ne')]
    at average
  simp [← average, degree, eq, Finsupp.sum]

theorem degree_ofIdeal (hI : I ≠ ⊥) : degree (ofIdeal I) = Real.log I.absNorm := by
  rw [degree_eq_log (FractionalIdeal.coeIdeal_ne_zero.2 hI) fun _ => rfl]
  simp [FractionalIdeal.coeIdeal_absNorm]

variable (a) in
noncomputable def sections : AddSubgroup K :=
  ⨅ v : HeightOneSpectrum (𝓞 K), (v.valuation K).leAddSubgroup (.exp (a v))

theorem mem_sections :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) :=
  AddSubgroup.mem_iInf

theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    simpa [← neg_le_iff_add_nonneg] using! (v.le_ord_iff x.toMul.ne_zero (n := -a v)).symm

theorem mem_iff_mem_sections (ne : 𝔟 ≠ 0) (eq : ∀ v, 𝔟.count K v = -a v) : x ∈ 𝔟 ↔
    x ∈ sections a := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [𝔟.zero_mem]
  · simp [𝔟.mem_iff_forall_count_le_ord ne hx, eq, mem_sections, HeightOneSpectrum.le_ord_iff _ hx]

open FractionalIdeal in
theorem bijOn_ofIdeal : Set.BijOn (ofIdeal (K := K)) {⊥}ᶜ (.Ici 0) := by
  have product := @finprod_heightOneSpectrum_factorization' (𝓞 K) _ K
  refine ⟨fun I _ v => count_coeIdeal_nonneg K v I, fun I hI J hJ eq => ?injective,
    fun a effective => ?surjective⟩
  case injective =>
    rw [← coeIdeal_inj (K := K), ← product (coeIdeal_ne_zero.2 hI),
      ← product (coeIdeal_ne_zero.2 hJ)]
    simp only [← ofIdeal_apply, eq]
  case surjective =>
    obtain ⟨𝔟, ne, eq⟩ := exists_count_eq K a.hasFiniteSupport
    have integral : 𝔟 ≤ 1 := by
      rw [← product ne]
      exact finprod_induction (· ≤ 1) le_rfl (fun _ _ => mul_le_one') fun v => zpow_le_one₀
        (by simp [pos_iff_ne_zero, v.ne_bot]) coeIdeal_le_one ((effective v).trans_eq (eq v).symm)
    obtain ⟨I, rfl⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, coeIdeal_ne_zero.1 ne, Finsupp.ext eq⟩

end Sections

variable {S T : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}

open Finset in
theorem card_Icc_ofIdeal_le_absNorm (hI : I ≠ ⊥) :
    Nat.card (Set.Icc 0 (ofIdeal I)) ≤ absNorm I := by
  classical
  set a := ofIdeal I
  have local_le (v) : #(Icc 0 (a v)) ≤ Real.exp (a v • v.logNorm) := by
    obtain ⟨k, eq⟩ := Int.eq_ofNat_of_zero_le (bijOn_ofIdeal.mapsTo hI v)
    have one_lt := HeightOneSpectrum.one_lt_absNorm v
    have le : (k + 1 : ℝ) ≤ absNorm v.asIdeal ^ k := mod_cast Nat.lt_pow_self one_lt
    simpa [a, eq, HeightOneSpectrum.logNorm, Real.exp_nat_mul, Real.exp_log, one_lt.pos] using le
  rw [← Nat.cast_le (α := ℝ)]
  calc _ = ∏ v ∈ a.support, (#(Icc 0 (a v)) : ℝ) := by simp [Finsupp.card_Icc]
    _ ≤ ∏ v ∈ a.support, Real.exp (a v • v.logNorm) := by grw [local_le]
    _ = Real.exp (degree a) := by simp [degree, Finsupp.sum, Real.exp_sum]
    _ = absNorm I := by simp [a, degree_ofIdeal hI, Real.exp_log, Nat.pos_iff_ne_zero, hI]

theorem exists_principal_add_mem_Icc (a : Divisor K) : ∃ x,
    principal K x + a ∈ Set.Icc 0 (ofIdeal (span {((discr K).natAbs.factorial : 𝓞 K)})) := by
  have ne := (discr K).natAbs.factorial_ne_zero
  obtain ⟨m, ⟨pos, le⟩, x, x_ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  rw [← principal_eq_ofIdeal (x := .mk0 _ (Nat.cast_ne_zero.2 ne)) (by simp)]
  refine ⟨.ofMul (.mk0 x x_ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  simpa using (order v).2.trans (v.ord_natCast_le_of_dvd ne (Nat.dvd_factorial pos le))

theorem index_range_principal_mem_Ioc :
    (principal K).range.index ∈ Set.Ioc 0 ((discr K).natAbs.factorial ^ finrank ℚ K) := by
  classical
  choose x small using exists_principal_add_mem_Icc (K := K)
  set I := span {((discr K).natAbs.factorial : 𝓞 K)}
  have invariant (a b) (same : principal K (x a) + a = principal K (x b) + b) :
      a - b ∈ (principal K).range :=
    ⟨x b - x a, by rw [map_sub, sub_eq_sub_iff_add_eq_add, ← same, add_comm]⟩
  obtain ⟨pos, le⟩ :
      (principal K).range.relIndex ⊤ ∈ Set.Ioc 0 (Nat.card (Set.Icc 0 (ofIdeal I))) :=
    AddSubgroup.relIndex_le_card_of_invariant (fun a => ⟨_, small a⟩) fun a b same =>
      invariant a b (Subtype.mk.inj same)
  have count := calc Nat.card (Set.Icc 0 (ofIdeal I))
    _ ≤ absNorm I := card_Icc_ofIdeal_le_absNorm (by simp [I, Nat.factorial_ne_zero])
    _ = (discr K).natAbs.factorial ^ finrank ℚ K := by
      rw [absNorm_span_natCast, RingOfIntegers.rank]
  exact AddSubgroup.relIndex_top_right (principal K).range ▸ ⟨pos, le.trans count⟩

instance finiteIndex_range_principal : (principal K).range.FiniteIndex :=
  ⟨index_range_principal_mem_Ioc.1.ne'⟩

variable (K) {L} in
noncomputable def norm : Divisor L →+ Divisor K :=
  Finsupp.liftAddHom fun w =>
    zmultiplesHom _ (.single (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K)))

omit [NumberField K] [NumberField L] in
@[simp] theorem norm_single (w : HeightOneSpectrum (𝓞 L)) (k : ℤ) :
    norm K (.single w k) = .single (w.under (𝓞 K)) (k * w.asIdeal.inertiaDeg (𝓞 K)) := by
  simp [norm]

end Divisor

open Divisor AddSubgroup

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

end NumberField
