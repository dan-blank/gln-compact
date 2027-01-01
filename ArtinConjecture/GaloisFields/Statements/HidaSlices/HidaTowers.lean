import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
open NumberField Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra ArtinGalois.Z
open ArtinGalois.Fam (CanP)
open DworkFamily.St (Gal Ql)
open ArtinGalois.ZW (Reached IsOf)
open ArtinGalois.ZV (AllSl)
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.HidaLevelTowers
section concl
variable [CanP]
def IsPtBC {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {A : ArtinGalois.Fam.F0 D} {𝔊 : ArtinGalois.Fam.Loci D c}
    {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0) {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c} (R : Reached D A) (Z : ArtinGalois.Fam.Over b 𝓕.A)
    (m : ℕ) (Zm : ArtinGalois.Fam.Over b (ArtinGalois.Fam.AbstractLevelHeckeAlgebra D c m)) (Yn : Zm.ext (ArtinGalois.Fam.integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (π' : Form) : Prop :=
  ∃ χ y Fs, ∃ yn : Zm.bar →+* Ql J.p, 𝓕.ZAppr Z χ y Fs ∧ ArtinGalois.Fam.FormLiesOnHidaFamily Zm (y.comp Z.bB) χ (Fs m) yn ∧
    Yn.comp (Zm.eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp yn ∧ (∀ o : b.c'.Br, Yn (Zm.eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
    letI := R.inst m; ∃ φ' : RamanujanSelberg.G (R.F R.m m) D.N → ℂ, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs m) φ' ∧ IsOf π' φ'
end concl
end ArtinGalois.HidaLevelTowers
