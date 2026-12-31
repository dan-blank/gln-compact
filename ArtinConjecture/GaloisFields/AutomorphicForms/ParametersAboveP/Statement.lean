import ArtinConjecture.GaloisFields.AutomorphicForms.DescendedForm.Statement
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam.DescentLocalUnramified
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep)
open LocalCorrespondence (lf)

theorem hF0 {B : Base} (D : Datum B) (A : F0 D) : D.F ≤ D.kF ⊔ A.M :=
  (le_sup_right : D.F ≤ B.E ⊔ D.F).trans le_sup_left

def Small {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] (w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)) : Prop :=
  ∃ P : Ideal Zb, Lies P w' ∧ ArtinGalois.Data.LieOverSamePlace A.Gv P A.Pv

def EmbeddingCompatible {B : Base} {D : Datum B} (A : F0 D) [NumberField ↥(D.kF ⊔ A.M)] {K1 : Fld} [NumberField K1]
    (hK : D.F ≤ K1) {w' : RamanujanSelberg.Pl ↥(D.kF ⊔ A.M)} {w : RamanujanSelberg.Pl K1} (e : LocalCorrespondence.Ext (lf w') (lf w)) : Prop :=
  ∀ x : D.F, e.f (algebraMap ↥(D.kF ⊔ A.M) (lf w').K (IntermediateField.inclusion (hF0 D A) x)) =
    algebraMap K1 (lf w).K (IntermediateField.inclusion hK x)

def WeilDeligneUnramifiedSum : Prop := LocalCorrespondence.LLC → ∀ (x : LocalCorrespondence.LF) (n : ℕ) (V : LocalCorrespondence.WD x n),
  (V.Unr ↔ ∃ U : Fin n → LocalCorrespondence.WD x 1, LocalCorrespondence.WD.IsSum U 0 V ∧ ∀ i, (U i).Unr) ∧
  (∀ V' : LocalCorrespondence.WD x n, LocalCorrespondence.WD.IsDual V V' → V'.Unr → V.Unr) ∧
  (V.Unr → ∃ a : Multiset ℂ, ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a)

def HkL : Prop := ∀ [CanP], ArtinGalois.Fam.CuspidalInduction.CompositumCyclicOfDegreeP → ArtinGalois.Fam.CuspidalInduction.PHk → AutomorphicInputs → AxisWeightMapUnique → ArtinGalois.Fam.DescentsExistUnique.WtPsi →
  ∀ (B : Base) (D : Datum B) (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ), A.Ari η → D.SatisfiesStandingConditions → D.S0p →
    ∃ (_ : NumberField ↥(D.kF ⊔ A.M)) (χ : RamanujanSelberg.G ↥(D.kF ⊔ A.M) 1 → ℂ) (h : RamanujanSelberg.IsCuspForm χ),
      ArtinGalois.Aut.Belongs B.iC ⟨1, one_pos, χ, h⟩ (A.psiEta η)

end ArtinGalois.Fam.DescentLocalUnramified
