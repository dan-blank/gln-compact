import ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.Reciprocity
import ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.ResidueField
import ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.WeilElementLift
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.BMid ArtinGalois.AutomorphyLiftingGlobalData Polynomial

namespace ArtinGaloisProofs.B3low

theorem prime_in_of_mem {P : Ideal Zb} (hP : P.IsPrime) {m : ℕ} (hm : m ≠ 0) (h : (m : Zb) ∈ P) :
    ∃ l ∈ m.primeFactors, (l : Zb) ∈ P := by
  have e : (m : Zb) = ∏ l ∈ m.primeFactors, (l : Zb) ^ (m.factorization l) := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hm]
    rw [Nat.prod_factorization_eq_prod_primeFactors]; push_cast; rfl
  rw [e] at h
  obtain ⟨l, hl, hl'⟩ := (hP.prod_mem_iff).1 h
  exact ⟨l, hl, hP.mem_of_pow_mem _ hl'⟩

end ArtinGaloisProofs.B3low
