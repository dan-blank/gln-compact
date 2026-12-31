import ArtinConjecture.AllFields.RigidSpaces.Etale
import ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import ArtinConjecture.AllFieldsProofs.RigidSpaces.KunzHeightFormula.PrimeChains
import ArtinConjecture.AllFieldsProofs.RigidSpaces.TangentVectors.Basic
namespace ArtinAllFields.Space
open IsLocalRing ArtinSoluble

variable (p : ℕ) [Fact p.Prime] {A B K L : Type} [CommRing A] [CommRing B] [Field K] [Field L] [FFinite p A]
include p

variable [IsNoetherianRing A]

theorem primeClosureDim_eq {P Q : Ideal A} [P.IsPrime] [Q.IsPrime] (hp : (p : A) ∈ P) (h : P ≤ Q) :
    (primeClosureDim P : ℕ∞) = primeClosureDim Q + (Q.map (Ideal.Quotient.mk P)).height := ArtinAllFieldsProofs.RTangent1.primeClosureDim_eq_main (p := p) hp h

theorem tanDim_eq [CharP A p] {P : Ideal A} [P.IsPrime] {x : A →+* K} (h : RingHom.ker x = P) :
    tanDim x = primeClosureDim P + (maximalIdeal (Localization.AtPrime P)).spanFinrank :=
  ArtinAllFieldsProofs.RTangent2.tanDim_prime (p := p) h

theorem regular_iff [CharP A p] {P : Ideal A} [P.IsPrime] {x : A →+* K} (h : RingHom.ker x = P) :
    IsRegularLocalRing (Localization.AtPrime P) ↔ ∃ (Q : Ideal A) (_ : Q.IsPrime), Q ≤ P ∧ tanDim x ≤ primeClosureDim Q := by
  have p0 : (p : A) = 0 := CharP.cast_eq_zero A p
  have mem (Q : Ideal A) : (p : A) ∈ Q := p0 ▸ Q.zero_mem
  rw [ArtinAllFieldsProofs.RTangent2.regular_iff_height P, tanDim_eq p h]
  constructor
  · intro le
    obtain ⟨Q, hQ, QP, hh⟩ := ArtinAllFieldsProofs.RTangent2.exists_prime_height P
    refine ⟨Q, hQ, QP, ?_⟩
    rw [← ENat.natCast_le_natCast, Nat.cast_add, primeClosureDim_eq p (mem Q) QP]
    exact add_le_add le_rfl (le.trans hh)
  · rintro ⟨Q, hQ, QP, le⟩
    rw [← ENat.natCast_le_natCast, Nat.cast_add, primeClosureDim_eq p (mem Q) QP, ENat.add_le_add_iff_left (ENat.natCast_ne_top _)] at le
    exact le.trans (ArtinAllFieldsProofs.RTangent2.height_map_le QP)

end ArtinAllFields.Space
