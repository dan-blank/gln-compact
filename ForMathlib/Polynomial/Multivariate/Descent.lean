import ForMathlib.Compatibility02.Lemmas
later_mathlib

namespace MvPolynomial

theorem exists_map_eq_smul {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] (N : Submonoid R)
    [IsLocalization N S] (P : MvPolynomial σ S) :
    ∃ n ∈ N, ∃ Q : MvPolynomial σ R, Q.map (algebraMap R S) = n • P := by
  let := algebraMvPolynomial (σ := σ) (R := R) (S := S)
  obtain ⟨⟨Q, _, n, hn, rfl⟩, eq⟩ := IsLocalization.surj (N.map (C (σ := σ))) P
  exact ⟨n, hn, Q, by simpa [mul_comm, Algebra.smul_def] using eq.symm⟩

variable (k : Type*) {L σ : Type*} [Field k] [CommRing L] [Algebra k L] (f : MvPolynomial σ L)

variable {f}

end MvPolynomial
