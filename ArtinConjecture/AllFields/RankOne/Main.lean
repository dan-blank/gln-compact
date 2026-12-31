import ArtinConjecture.AllFields.RankOne.AdelicComparison
import ArtinConjecture.AllFields.RankOne.ArtinFormalism
import ArtinConjecture.AllFields.RankOne.PadicAvatar
import ArtinConjecture.AllFields.RankOne.ClassFieldTheory
import ArtinConjecture.AllFields.RankOne.ArtinReciprocity
import ArtinConjecture.AllFields.RankOne.TateGammaInductivity
import ArtinConjecture.SolubleLayers.ZetaCocycles.FormCusp
namespace ArtinAllFields.RankOneForms

theorem target : ArtinAllFieldsProofs.Z.Target := ArtinAllFieldsProofs.Z.Final.target_of_inputs ArtinReciprocity₂.inputRec inputTate ArtinReciprocity₂.inputLocIndex

theorem rankOneKatzMeasure_of_isStd₂ {p : ℕ} [Fact p.Prime] (B : ArtinSoluble.Z.Base p) (h : B.IsStd) : ArtinAllFieldsProofs.C.RankOneKatzMeasure B :=
  ArtinAllFieldsProofs.C.rankOneKatzMeasure_of_katzMeasureTheorem RegularReciprocity.LocalGlobal₂.locSan.1 classFieldTheory_holds₃ padicAvatarExists_holds B h (bridge p ArtinFormalism₄.norm ArtinFormalism₄.artin B h classFieldTheory_holds₃ target)

end ArtinAllFields.RankOneForms
