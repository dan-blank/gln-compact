import AnabelianGeometry.Foundations.Curves.FrobeniusEigenvalueBound.KillingPolynomial
import AnabelianGeometry.Foundations.Curves.FrobeniusEigenvalueBound.KummerCharacters
/-! d over a general algebraic closure `Ω`, and the end: what `eigenvalueNormBound_range_of_unramified` asks. Hypotheses, not proved here: `weil` (a), `tame`,
`hF` (`L` is a function field) and compactness of the group. -/
noncomputable section
open PadicSections PadicSections.G PadicSections.B HE Polynomial
namespace PadicSections.G.FrobeniusEigenvalueBound
variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]

/-- `g` lies in the inertia group of a place of `Ω` over no place of `S`: gln's `IsFrobeniusOffSet S g 1`. -/
def InertOff (S : Set (ValuationSubring K)) (g : Ω ≃ₐ[K] Ω) : Prop :=
  ∃ A : ValuationSubring Ω, A ≠ ⊤ ∧ A.comap (algebraMap K Ω) ∉ S ∧ ∀ y ∈ A, A.valuation (g y - y ^ 1) < 1

/-- Inertia off `S` moves along an isomorphism of algebraic closures. -/
theorem InertOff.transport (e : Ω ≃ₐ[K] Cl K) {S : Set (ValuationSubring K)} {g : GK K} (h : IsInertOff S g) : InertOff S (e.trans (g.trans e.symm)) := by
  obtain ⟨O, hO, hS, hi⟩ := h
  refine ⟨O.comap (e : Ω →+* Cl K), fun h => hO (eq_top_iff.2 fun y _ => ?_), ?_, fun y hy => ?_⟩
  · have : e.symm y ∈ O.comap (e : Ω →+* Cl K) := h ▸ ValuationSubring.mem_top _
    rw [ValuationSubring.mem_comap] at this; simpa using this
  · have : (O.comap (e : Ω →+* Cl K)).comap (algebraMap K Ω) = O.comap (algebraMap K (Cl K)) := by ext a; simp [ValuationSubring.mem_comap]
    rw [this]; exact hS
  · let _ : Algebra Ω (Cl K) := (e : Ω →+* Cl K).toAlgebra
    refine (val_lt_one_iff (O := O) (V := O.comap (e : Ω →+* Cl K)) rfl _).1 ?_
    have : algebraMap Ω (Cl K) ((e.trans (g.trans e.symm)) y - y ^ 1) = g (e y) - e y := by
      show e (e.symm (g (e y)) - y ^ 1) = _
      rw [map_sub, e.apply_symm_apply, pow_one]
    rw [this]; exact hi _ hy

/-- A nonzero element of finite order is a constant, and conversely. -/
theorem isOfFinOrder_iff_mem_kSet [CharP (Cl K) ℓ] {y : Cl K} (y0 : y ≠ 0) : IsOfFinOrder y ↔ y ∈ kSet (K := K) ℓ := by
  have hℓ : ℓ.Prime := Fact.out
  constructor
  · intro h
    let := ZMod.algebra (Cl K) ℓ
    obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact (mem_kSet_iff_isAlgebraic hℓ y).2 (IsIntegral.isAlgebraic (.of_pow hn (e ▸ isIntegral_one)))
  · rintro ⟨n, hn, e⟩
    have h1 : 1 < ℓ ^ n := Nat.one_lt_pow (by omega) hℓ.one_lt
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨ℓ ^ n - 1, by omega, mul_right_cancel₀ y0 ?_⟩
    rw [← pow_succ, Nat.sub_add_cancel h1.le, e, one_mul]

variable [CharP (Cl K) ℓ] {L : Subfield (Cl K)} [Algebra (ClosureConstantField (K := K) ℓ) L]
    (halg : ∀ a, ((algebraMap (ClosureConstantField (K := K) ℓ) L a : L) : Cl K) = a) (hL : ClosureConstantField (K := K) ℓ ≤ L)
    (hKL : ∀ a : K, algebraMap K (Cl K) a ∈ L) (gen : Generated ℓ L) (hF : IsFunField (ClosureConstantField (K := K) ℓ) L)
    (weil : WeilKillsTorsion) (pℓ : p ≠ ℓ) (tame : ∀ c, TameInertia ℓ L (p ^ c))
    {S : Set (ValuationSubring K)} (sf : S.Finite) (φ : Ω ≃ₐ[K] Ω) {d : ℕ} (hd : 1 ≤ d) (hφ : ∀ y, IsOfFinOrder y → φ y = y ^ ℓ ^ d)
include halg hL hKL gen hF weil pℓ tame sf hd hφ

/-- d. Weil's polynomial times `X ^ m - 1` makes every Kummer class unramified off `S` trivial over the constants' closure. -/
theorem exists_killing_word :
    ∃ P : ℤ[X], P.Monic ∧ (∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = ((ℓ ^ d : ℕ) : ℝ)) ∧ ∃ m, 0 < m ∧ ∀ (c : ℕ) (x : Ω), x ≠ 0 →
      (∀ g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y}, g x ^ p ^ c = x ^ p ^ c) →
      (∀ g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y}, InertOff S g → g x = x) →
      ∀ g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y}, g (word φ (P * (X ^ m - 1)) x) = word φ (P * (X ^ m - 1)) x := by
  let e : Ω ≃ₐ[K] Cl K := IsAlgClosure.equiv K Ω (Cl K)
  have mem : ∀ g : Ω ≃ₐ[K] Ω, g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} ↔ ∀ u, IsOfFinOrder u → g u = u := fun g => by
    rw [mem_fixingSubgroup_iff]; rfl
  have push : ∀ {u : Ω}, IsOfFinOrder u → IsOfFinOrder (e u) := fun h => (e : Ω →* Cl K).isOfFinOrder h
  have pull : ∀ {y : Cl K}, y ≠ 0 → y ∈ kSet (K := K) ℓ → IsOfFinOrder (e.symm y) := fun y0 h => (e.symm : Cl K →* Ω).isOfFinOrder ((isOfFinOrder_iff_mem_kSet y0).2 h)
  have back : ∀ g ∈ GeometricGroupOfSubfield L, e.trans (g.trans e.symm) ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} := fun g hg =>
    (mem _).2 fun u hu => by
      show e.symm (g (e u)) = u
      rw [hg _ (hL (Subfield.subset_closure ((isOfFinOrder_iff_mem_kSet (push hu).isUnit.ne_zero).1 (push hu)))), e.symm_apply_apply]
  have forth : ∀ g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y}, e.symm.trans (g.trans e) ∈ GeometricGroupOfSubfield L := fun g hg x hx =>
    gen.le (M := RingHom.eqLocusField ((e.symm.trans (g.trans e) : GK K) : Cl K →+* Cl K) (RingHom.id _)) (fun a => (e.symm.trans (g.trans e)).commutes a) (fun y hy => by
      show e (g (e.symm y)) = y
      by_cases y0 : y = 0
      · simp [y0]
      rw [(mem g).1 hg _ (pull y0 hy), e.apply_symm_apply]) hx
  obtain ⟨P, hP, hb, m, hm, hw⟩ := exists_killing_word_closure halg hL hKL gen hF sf (e.symm.trans (φ.trans e)) hd (fun y hy => by
    show e (φ (e.symm y)) = _
    by_cases y0 : y = 0
    · simp [y0, (Fact.out : ℓ.Prime).ne_zero]
    rw [hφ _ (pull y0 hy), map_pow, e.apply_symm_apply]) Fact.out pℓ weil tame
  refine ⟨P, hP, hb, m, hm, fun c x x0 h1 h2 g hg => e.injective ?_⟩
  have h := hw c (e x) ((_root_.map_ne_zero _).2 x0) (fun g hg => by simpa using congrArg e (h1 _ (back g hg)))
    (fun g hg i => by simpa using congrArg e (h2 _ (back g hg) (.transport e i))) _ (forth g hg)
  rw [← map_word] at h
  simpa using h

/-- The end: what `eigenvalueNormBound_range_of_unramified` asks. -/
theorem norm_sq_mul_card_le_one [CompactSpace (fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y})]
    (Λ : fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} →* Multiplicative (PadicAlgCl p)) (hΛ : Continuous Λ) (a : PadicAlgCl p)
    (ur : ∀ g, InertOff S g.1 → Λ g = 1) (h : ∀ g g', g'.1 * φ = φ * g.1 → (Λ g).toAdd = a * (Λ g').toAdd) (y) (hy : Λ y ≠ 1)
    (ι : PadicAlgCl p →+* ℂ) : ‖ι a‖ ^ 2 * (ℓ ^ d : ℕ) ≤ 1 := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Ω := IsAlgClosure.isAlgebraic
  have pΩ : (p : Ω) ≠ 0 := fun h => pℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((CharP.cast_eq_zero_iff (Cl K) ℓ p).1
    (by rw [← map_natCast (IsAlgClosure.equiv K Ω (Cl K)), h, map_zero]))).symm
  have mem : ∀ g : Ω ≃ₐ[K] Ω, g ∈ fixingSubgroup (Ω ≃ₐ[K] Ω) {y : Ω | IsOfFinOrder y} ↔ ∀ u, IsOfFinOrder u → g u = u := fun g => by
    rw [mem_fixingSubgroup_iff]; rfl
  obtain ⟨P, hP, hb, m, hm, hw⟩ := exists_killing_word halg hL hKL gen hF weil pℓ tame sf φ hd hφ
  refine norm_sq_mul_le_one (pow_pos (Fact.out : ℓ.Prime).pos d) hm P hb hP a (aeval_eq_zero_of_kummer pΩ _ φ (fun i g => (mem _).2 fun u hu => ?_) _ hφ
    (fun g u hu => (mem g.1).1 g.2 u hu) {g | InertOff S g.1} _ (fun c x x0 h1 h2 g => hw c x x0 (fun g hg => h1 ⟨g, hg⟩) (fun g hg i => h2 ⟨g, hg⟩ i) g.1 g.2) Λ hΛ ur a h y hy) ι
  have e : g.1 ((φ ^ i) u) = (φ ^ i) u := (mem g.1).1 g.2 _ (((φ ^ i : Ω ≃ₐ[K] Ω) : Ω →* Ω).isOfFinOrder hu)
  exact (congrArg (φ ^ i).symm e).trans ((φ ^ i).symm_apply_apply u)
end PadicSections.G.FrobeniusEigenvalueBound
