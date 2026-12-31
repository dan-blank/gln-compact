import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.NagataSubstitution.Statement
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.NagataSubstitution.Field

universe u

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

open MvPolynomial

theorem nagataSubstitution_lemma2 : unitCoeffDvdCancel.{u} := by
  intro A _ q h t ⟨D, hD⟩ hdiv
  set I : Ideal A := Ideal.span {t}
  set π := Ideal.Quotient.mk I
  have hq : q.map π ∈ nonZeroDivisors (Polynomial (A ⧸ I)) := by
    by_contra hn
    obtain ⟨a, ha, ha0⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hn
    have h1 := congrArg (fun p => p.coeff D) ha0
    simp only [Polynomial.coeff_smul, Polynomial.coeff_map, smul_eq_mul,
      Polynomial.coeff_zero] at h1
    exact ha ((hD.map π).mul_left_eq_zero.mp h1)
  have hqh : q.map π * h.map π = 0 := by
    obtain ⟨c, hc⟩ := hdiv
    rw [← Polynomial.map_mul, hc, Polynomial.map_mul, Polynomial.map_C]
    have : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
    simp [this]
  have hh : h.map π = 0 := (mul_left_mem_nonZeroDivisors_eq_zero_iff hq).mp hqh
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton, ← Ideal.map_span,
    Ideal.mem_map_C_iff]
  intro m
  have h1 := congrArg (fun p => p.coeff m) hh
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

theorem nagataSubstitution_lemma6 {S σ : Type*} [CommRing S] [IsLocalRing S]
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal S, IsNilpotent x) (P : MvPolynomial σ S)
    (hP : IsUnit (map (IsLocalRing.residue S) P)) : IsUnit P := by
  rw [MvPolynomial.isUnit_iff] at hP ⊢
  obtain ⟨h0, h1⟩ := hP
  refine ⟨?_, fun i hi => hnil _ ?_⟩
  · rw [coeff_map] at h0
    exact (isUnit_map_iff (IsLocalRing.residue S) _).mp h0
  · have h2 := h1 i hi
    rw [coeff_map] at h2
    exact (IsLocalRing.residue_eq_zero_iff _).mp h2.eq_zero

theorem nagataSubstitution_lemma8 {S k : Type*} [CommRing S] [CommRing k] (φ : S →+* k) {g : ℕ}
    (N : Fin g → ℕ) (p : MvPolynomial (Fin (g + 1)) S) :
    map φ (nagataPolySubst S N p) = nagataPolySubst k N (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [nagataPolySubst]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    congr 1
    cases i using Fin.cases <;> simp [nagataPolySubst]

theorem nagataSubstitution_lemma7 {S k : Type*} [CommRing S] [CommRing k] (φ : S →+* k) {g : ℕ}
    (p : MvPolynomial (Fin (g + 1)) S) (D : ℕ) :
    map φ ((finSuccEquiv S g p).coeff D) = (finSuccEquiv k g (map φ p)).coeff D := by
  ext m
  simp [coeff_map, finSuccEquiv_coeff_coeff]

theorem nagataSubstitution_lemma9 {k : Type*} [Field k] {g : ℕ} (f : MvPolynomial (Fin (g + 1)) k) :
    nagataPolySubst k (fun j : Fin g => (2 + f.totalDegree) ^ (j.val + 1)) = nagataAlgHom f 1 := by
  apply MvPolynomial.algHom_ext
  intro i
  cases i using Fin.cases <;> simp [nagataPolySubst, nagataAlgHom, Fin.succ_ne_zero]

theorem nagataSubstitution_lemma4 (S : Type*) [CommRing S] [IsLocalRing S] :
    ∀ n, contentOneSubmonoid S n ≤ nonZeroDivisors (MvPolynomial (Fin n) S) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have hf' : map (IsLocalRing.residue S) f ≠ 0 := hf
    rw [CompatibilityTheory.MvPolynomial.eq_C_of_isEmpty f] at hf' ⊢
    rw [map_C, ne_eq, C_eq_zero] at hf'
    exact ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp hf').map C |>.mem_nonZeroDivisors
  | succ n ih =>
    intro f hf
    have hf' : map (IsLocalRing.residue S) f ≠ 0 := hf
    obtain ⟨D, hD⟩ : ∃ D, (finSuccEquiv S n f).coeff D ∈ contentOneSubmonoid S n := by
      by_contra hno
      push Not at hno
      apply hf'
      ext μ
      have h1 := hno (μ 0)
      have h2 : map (IsLocalRing.residue S) ((finSuccEquiv S n f).coeff (μ 0)) = 0 := by
        by_contra h3; exact h1 h3
      rw [nagataSubstitution_lemma7] at h2
      have h4 := congrArg (coeff (Finsupp.tail μ)) h2
      rw [CompatibilityTheory.MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail] at h4
      simpa using h4
    have hF : finSuccEquiv S n f ∈ nonZeroDivisors (Polynomial (MvPolynomial (Fin n) S)) := by
      by_contra hn
      obtain ⟨a, ha, ha0⟩ := Polynomial.notMem_nonZeroDivisors_iff.mp hn
      have h1 := congrArg (fun p => p.coeff D) ha0
      simp only [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero] at h1
      exact ha ((mul_right_mem_nonZeroDivisors_eq_zero_iff (ih hD)).mp h1)
    exact mem_nonZeroDivisors_of_injective (finSuccEquiv S n).injective hF

theorem nagataSubstitution_lemma5 (S : Type*) [CommRing S] {g : ℕ} (t : MvPolynomial (Fin g) S) :
    finSuccEquiv S g (rename Fin.succ t) = Polynomial.C t := by
  induction t using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

end AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution
