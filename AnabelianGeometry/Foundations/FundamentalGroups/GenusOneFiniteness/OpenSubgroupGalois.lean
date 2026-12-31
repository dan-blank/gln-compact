import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.LevelsAndTraceFunctions
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.AlgebraicClosure
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.FixedField
import AnabelianGeometry.Foundations.Valuations.ResidueFields.Cardinality
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Curves.UltraproductPlaces.Membership
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.GaloisAction
import AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.IntegralResidues
import AnabelianGeometry.Foundations.Valuations.DecompositionGroup.ResidueAlgebraic
import AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Lemmas

noncomputable section
open Pointwise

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

end J

end OpenSubgroupGaloisBaseChange
end G
end PadicSections
