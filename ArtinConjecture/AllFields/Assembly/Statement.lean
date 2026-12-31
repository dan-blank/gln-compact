import ArtinConjecture.AllFields.Assembly.Induction.FlagsLatticesDefs
import ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
import Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
noncomputable section
open NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
namespace ArtinAllFields.Top
open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O]

def idx (E : ImagQuad p) (w : Place p) (i : Fin (n + 1)) : Fin (n + 1) := if w ∈ E.P then i.rev else i

def IsArtin (art : LocalCorrespondence.ArtinMapFamily) {K : IntermediateField ℚ Qb} [NumberField K] (v : Pl K) (P : QPlace) (g : GQ) (a : (Fv K v)ˣ) : Prop :=
  ∃ (i : Qb →+* (LocalCorrespondence.lf v).Kb) (w : (LocalCorrespondence.lf v).W), RegularReciprocity.St.Over v i ∧
    (∀ z : AlgebraicIntegers₃, z ∈ P.ideal ↔ spectralNorm (LocalCorrespondence.lf v).K (LocalCorrespondence.lf v).Kb (i z) < 1) ∧ LocalCorrespondence.LF.deg w = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i w g ∧ art (LocalCorrespondence.lf v) w = a

end ArtinAllFields.Top
