import Mathlib
import AnabelianGeometry.Foundations.Curves.DualCohomology.RiemannRochSpaces
import AnabelianGeometry.Foundations.FundamentalGroups.ChainFixers.Defs
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import AnabelianGeometry.Foundations.FundamentalGroups.GeneratorRank.RankGenusFormula

noncomputable section

namespace PadicSections
namespace G

open B HR MoebiusChainField ChainFixerTower

namespace ChainFixerRank

def eqv (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    CgChar l (⊤ : Subgroup H) ≃ CgChar l H where
  toFun f := ⟨f.1.comp (Subgroup.topEquiv (G := H)).symm.toMonoidHom, by
    have hc : Continuous (fun h : H => ((Subgroup.topEquiv (G := H)).symm h : (⊤ : Subgroup H))) :=
      continuous_id.subtype_mk _
    exact f.2.preimage hc⟩
  invFun f := ⟨f.1.comp (Subgroup.topEquiv (G := H)).toMonoidHom, by
    have hc : Continuous (fun h : (⊤ : Subgroup H) => (Subgroup.topEquiv (G := H) h : H)) :=
      continuous_subtype_val
    exact f.2.preimage hc⟩
  left_inv f := by apply Subtype.ext; ext x; rfl
  right_inv f := by apply Subtype.ext; ext x; simp

end ChainFixerRank

end G
end PadicSections
