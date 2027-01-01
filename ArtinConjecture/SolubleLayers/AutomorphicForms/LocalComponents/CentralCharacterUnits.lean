import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Functoriality.SmallRank.AutomorphicForms.AbelianSurfaceModularity.FrobeniusPowerSums
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.PeriodMatrixLaws
import ArtinConjecture.SolubleLayers.ZetaCocycles.Weil
import ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter
open NumberField Filter Topology
namespace ArtinSoluble.X.D9.CentralCharacterUnits
open ArtinGalois.Fam (IsAlmostSphericalCuspForm IsCentralCharacterAvatar HasEmbeddingParameter HasWt lamOf parOf)
open DworkFamily.St (Ql Gal Rep)
open LocalCorrespondence (lf)
variable {p n : ℕ} [Fact p.Prime] {K : DworkFamily.St.Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {ρ ρ' : DworkFamily.St.Rep p 1} {w : RamanujanSelberg.Pl K}
  {i : DworkFamily.St.Qb →+* (lf w).Kb} {u : (lf w).W} {s : DworkFamily.St.AbsGaloisRat} {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

variable {B : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum B}

theorem unr {x} {V : LocalCorrespondence.WD x n} (h : V.Unr) {u} (d : LocalCorrespondence.LF.deg u = 0) : V.ρ u = 1 := Matrix.ext_iff_mulVec.2 fun v => by
  have := h.2.ge (Submodule.mem_top (x := v))
  simp only [LocalCorrespondence.WD.inv, Submodule.mem_iInf] at this
  simpa [sub_eq_zero, Matrix.sub_mulVec] using this u d

end CentralCharacterUnits

end ArtinSoluble.X.D9
