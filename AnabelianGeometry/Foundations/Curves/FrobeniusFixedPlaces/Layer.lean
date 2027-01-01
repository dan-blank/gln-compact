import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import AnabelianGeometry.Foundations.Curves.Curves.FiniteFieldCounts.CanonicalDegreeCount
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.EffectiveInvariantDivisors
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.PicardIsomorphism
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.GeometricInstance
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus
import AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace LayerFrobenius

open B

theorem exists_pow_prime_pow_eq_self₂ {k : Type} [Field k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (h : PadicSections.V.IsAlgebraicOverFiniteField k) (x : k) : ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := by
  letI : Algebra (ZMod p) k := ZMod.algebra k p
  have hi : IsIntegral (ZMod p) x := (h x).tower_top
  let K := IntermediateField.adjoin (ZMod p) ({x} : Set k)
  have : FiniteDimensional (ZMod p) K := IntermediateField.adjoin.finiteDimensional hi
  have : Finite K := Module.finite_of_finite (ZMod p)
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ Module.finrank (ZMod p) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card]
  refine ⟨Module.finrank (ZMod p) K, Module.finrank_pos, ?_⟩
  have h1 := FiniteField.pow_card (⟨x, IntermediateField.mem_adjoin_simple_self _ x⟩ : K)
  rw [hcard] at h1
  exact congrArg Subtype.val h1

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

end LayerFrobenius
end G
end PadicSections
