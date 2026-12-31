import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.Main
import AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace PlaceFrobeniusOrbits

open B CurveWithGaloisAction

theorem frEx (p : ℕ) [Fact p.Prime] {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [CharP K p]
    (hK : B.IsFunField ka K) (s : ValuationSubring (HE.Cl K)) (hs : s ≠ ⊤) :
    ∃ d : ℕ, HE.DegIs p s d ∧ ∃ g : HE.GK K, HE.Fr p g s d := by
  have := finite_residueField_below hK s hs
  set R := IsLocalRing.ResidueField (HE.below s)
  have hpA : ((p : ℕ) : HE.below s) = 0 := by
    apply Subtype.ext
    rw [SubringClass.coe_natCast, ZeroMemClass.coe_zero]
    exact CharP.cast_eq_zero K p
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
    rw [← map_natCast (IsLocalRing.residue (HE.below s)), hpA, map_zero])
  let _ : Fintype R := Fintype.ofFinite R
  obtain ⟨d, -, hd⟩ := FiniteField.card R p
  obtain ⟨g, hstab, hfr⟩ := exists_frobenius_algClosure_pow_card s 1
  refine ⟨d, ?_, g, d.pos, hstab, fun a ha => ?_⟩
  · show Nat.card R = p ^ (d : ℕ)
    rw [Nat.card_eq_fintype_card, hd]
  · have h := hfr a ha
    rwa [pow_one, Nat.card_eq_fintype_card, hd] at h

end PlaceFrobeniusOrbits
end G
end PadicSections
