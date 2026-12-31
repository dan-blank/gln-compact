import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

theorem exists_card_residueField_eq_prime_pow₂ {C : Type} [Field C] (p : ℕ) (hp : p.Prime) (hC : ((p : ℕ) : C) = 0)
    (s : ValuationSubring C) (h : Nat.card (IsLocalRing.ResidueField s) ≠ 0) :
    ∃ n : ℕ, 1 ≤ n ∧ Nat.card (IsLocalRing.ResidueField s) = p ^ n := by
  have : Finite (IsLocalRing.ResidueField s) := Nat.finite_of_card_ne_zero h
  letI := Fintype.ofFinite (IsLocalRing.ResidueField s)
  have hs : ((p : ℕ) : s) = 0 := Subtype.ext (by push_cast; exact hC)
  have h0 : ((p : ℕ) : IsLocalRing.ResidueField s) = 0 := by
    rw [← map_natCast (IsLocalRing.residue s), hs, map_zero]
  have : CharP (IsLocalRing.ResidueField s) p := (CharP.charP_iff_prime_eq_zero hp).2 h0
  obtain ⟨n, -, hn⟩ := FiniteField.card (IsLocalRing.ResidueField s) p
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem natCast_eq_zero_of_charP_closure {C : Type} [Field C] (p : ℕ) [CharP (HE.Cl C) p] : ((p : ℕ) : C) = 0 := by
  apply (algebraMap C (HE.Cl C)).injective
  rw [map_natCast, map_zero]
  exact CharP.cast_eq_zero _ p

theorem exists_frobenius_degree_of_frobAt {C : Type} [Field C] (p : ℕ) (hp : p.Prime) [CharP (HE.Cl C) p] (g : HE.GK C)
    (w : ValuationSubring (HE.Cl C)) (hg : HE.FrobAt g w) : ∃ D : ℕ, HE.Fr p g w D ∧ FunctionFieldLFunctionRoots.qw w = p ^ D := by
  have hN : Nat.card (IsLocalRing.ResidueField (HE.below w)) ≠ 0 := by
    intro h0
    have := hg.2 0 w.zero_mem
    rw [h0, pow_zero, map_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at this
    exact lt_irrefl _ this
  obtain ⟨n, hn1, hn⟩ := exists_card_residueField_eq_prime_pow₂ p hp (natCast_eq_zero_of_charP_closure (C := C) p) (HE.below w) hN
  refine ⟨n, ⟨hn1, hg.1, fun a ha => ?_⟩, hn⟩
  have := hg.2 a ha
  rwa [hn] at this

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
