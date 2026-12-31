import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCoverDefs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CharacterConjugation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.StableOpenSubgroup.ProcyclicAndRank
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E}

instance instNormalCommonKernel : (Uab pr M).Normal :=
  ⟨fun f hf e => ⟨(MonoidHom.normal_ker pr).conj_mem f hf.1 e, fun l hl => hf.2 _ (isCharacterModOn_comp_conj hl e)⟩⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
