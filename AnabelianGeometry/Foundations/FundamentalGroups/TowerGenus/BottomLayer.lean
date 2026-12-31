import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.KummerGroupCount.Main
import AnabelianGeometry.Foundations.Curves.KummerHurwitz.Main
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.RootsOfUnity
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.KummerStatement
import AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.LayerExtension
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.LayerFunctionField
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GenusTorsionTransport

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

def ptTwBigK_e (S : Set (HPlace k L)) : L ≃+* towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) :=
  RingEquiv.ofBijective (algebraMap L (towerLayerField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S))))
    ⟨(algebraMap L _).injective, fun x => by
      have : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
      have h : IntermediateField.fixedField (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)) = ⊥ := by
        rw [← IntermediateField.fixingSubgroup_bot]
        exact InfiniteGalois.fixedField_fixingSubgroup ⊥
      have hx : (x : twT k L A l S) ∈ (⊥ : IntermediateField L (twT k L A l S)) := h ▸ x.2
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hx
      exact ⟨c, Subtype.ext hc⟩⟩

end G
end PadicSections

end
