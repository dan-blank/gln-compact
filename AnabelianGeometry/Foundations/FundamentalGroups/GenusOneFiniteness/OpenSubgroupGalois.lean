import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.MatchingDefs
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField
import AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import AnabelianGeometry.Foundations.Valuations.ResidueFields.Cardinality
import AnabelianGeometry.Foundations.FundamentalGroups.CuspInertia.CanonicalCuspElements
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.CuspGroupInvariance
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.InnerInertia
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.DataAtGoodPlace
import AnabelianGeometry.Foundations.NumberFields.GoodPlaces.UnitAlmostEverywhere
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFrobeniusCriterion.LocalGenusZeroData

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace OpenSubgroupGaloisBaseChange

theorem fr_of {K : Type} [Field K] {p N : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)}
    (hF : HE.FrobAt g u) (hN : 1 ≤ N) (hq : GenusZeroNumberField.nrm u = p ^ N) : HE.Fr p g u N := by
  refine ⟨hN, hF.1, fun a ha => ?_⟩
  have := hF.2 a ha
  unfold GenusZeroNumberField.nrm at hq
  rwa [hq] at this

end OpenSubgroupGaloisBaseChange
end G
end PadicSections

namespace PadicSections
namespace G
namespace OpenSubgroupGaloisBaseChange

section J
variable {K : Type} [Field K] (H : Subgroup (HE.GK K)) (hO : IsOpen (H : Set (HE.GK K)))
  (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H] HE.Cl K)

include hO in
theorem fixedFieldGaloisMap_mem (g : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H)) : OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g ∈ H := by
  rw [← SetLike.mem_coe, ← (galoisGroupFixedFieldEmbedding_holds K H hO j).2.2]; exact ⟨g, rfl⟩

def openSubgroupGaloisEquiv : HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) ≃* H :=
  MulEquiv.ofBijective (MonoidHom.mk' (fun g => (⟨OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j g, fixedFieldGaloisMap_mem H hO j g⟩ : H))
    (fun a b => Subtype.ext ((galoisGroupFixedFieldEmbedding_holds K H hO j).1 a b)))
    ⟨fun a b h => (galoisGroupFixedFieldEmbedding_holds K H hO j).2.1.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨g, hg⟩ := (show (y : HE.GK K) ∈ Set.range (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j) by
        rw [(galoisGroupFixedFieldEmbedding_holds K H hO j).2.2]; exact y.2)
      exact ⟨g, Subtype.ext hg⟩⟩

variable {E : Type} [Group E] (π : E →* HE.GK K)

def rho : H.comap π →* HE.GK (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup H) :=
  (openSubgroupGaloisEquiv H hO j).symm.toMonoidHom.comp (π.subgroupComap H)

end J

end OpenSubgroupGaloisBaseChange
end G
end PadicSections
