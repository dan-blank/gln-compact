import GaussianModel.LanglandsGroup.Models.Transfer
import GaussianModel.LanglandsGroup.Models.GL2
import GaussianModel.LanglandsGroup.Models.Isogeny
import GaussianModel.SteinbergRankThree.Congruence.SteinbergForms
import GaussianModel.LanglandsGroup.AutomorphicForms.Main
import GaussianModel.LanglandsGroup.AutomorphicForms.GL1
import GaussianModel.LanglandsGroup.AutomorphicForms.GL2
import GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Representation
import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.Trichotomy
import GaussianModel.SteinbergRankThree.Automorphic.Covers.Main
import GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Main
import GaussianModel.SteinbergRankThree.Automorphic.RankinBound.Main
import GaussianModel.SteinbergRankThree.Automorphic.CompactImage.Main
import GaussianModel.SteinbergRankThree.Automorphic.LargeValues.Main
import GaussianModel.SteinbergRankThree.Automorphic.Blocks.Main
import GaussianModel.SteinbergRankThree.Automorphic.PhaseRigidity.Main

namespace LanglandsGroupTheory.Equipped
open GaussianFoundations GaussianFoundations.Integers Statement

variable [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] [HasNeutralRetraction] [ConstantsDecide] {L : Lin} [World L]
  [large : Integers.Large L] (h : Equipped L) (Θ : Integers.Theta L) {E : Type} [Field E] [NumberField E] {α : Ideles.Place E → Multiset ℂ}
include h

theorem of_origins (k : ∀ O : SteinbergRankThree.Origin, Represents O.codes.Θ α) : Represents Θ α :=
  have ⟨O, copy⟩ := h.exists_origin large.swaps
  (copy.inherits.reaches (reaches_self (P := fun _ _ Θ => Represents Θ α) (k O))).represents h.hard Θ

theorem character (c : IsCharacter α) : Represents Θ α :=
  h.of_origins Θ fun O => represents_character (hasClassFields_ground O.codes (Classical.arbitrary _)) c

theorem cuspForm : IsCuspForm α → Represents Θ α := by
  rintro ⟨f, rfl⟩
  refine Reaches.represents ((h.reaches_traces f).mono ?_) h.hard Θ
  rintro _ _ _ _ ⟨_, _, _, _, rfl, t⟩
  exact represents_cuspForm t

end LanglandsGroupTheory.Equipped
