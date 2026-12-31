import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.WithLevel.Defs
import AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.RootStatements
import AnabelianGeometry.Foundations.ClassFieldTheory.FrobeniusElements.WellDefinedValue
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums
import AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import AnabelianGeometry.Foundations.Valuations.FunctionFieldPlaces.ConstantsInValuationRing
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.PlaceDegree

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem exists_pow_eq_one_of_isOpen_ker {G : Type} [Group G] (et : HE.GK K →* G)
    (ho : IsOpen ((et.ker : Subgroup (HE.GK K)) : Set (HE.GK K))) :
    ∃ n : ℕ, 0 < n ∧ ∀ g, et g ^ n = 1 := by
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : Finite (HE.GK K ⧸ et.ker) := Subgroup.quotient_finite_of_isOpen _ ho
  refine ⟨Nat.card (HE.GK K ⧸ et.ker), Nat.card_pos, fun g => ?_⟩
  have h1 : (QuotientGroup.mk g : HE.GK K ⧸ et.ker) ^ Nat.card (HE.GK K ⧸ et.ker) = 1 :=
    pow_card_eq_one'
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker] at h1
  rw [← map_pow, h1]

theorem isHecke_mono {R : Type} [CommMonoid R] {M0 M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (h : IsHecke M0 ch) (hs : M0 ⊆ M) : IsHecke M ch :=
  ⟨h.1, h.2.1, fun x hx hM => h.2.2 x hx fun v hv => hM v (hs hv)⟩

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
