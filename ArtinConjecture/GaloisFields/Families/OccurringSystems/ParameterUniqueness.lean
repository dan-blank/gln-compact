import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CuspFormClasses
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IsobaricFromComparison
open ArtinGalois.Fam
open DworkFamily.St (Ql)

section forms
variable {K : Type} [Field K] [NumberField K]

theorem satake_eq_of_mem_span (f : RamanujanSelberg.Form K) (hf : ArtinGalois.Aut.Sph f.φ) {w : RamanujanSelberg.Pl K} {ψ : RamanujanSelberg.G K f.n → ℂ} {a b : Multiset ℂ}
    (hψ : ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ) (h0 : ψ ≠ 0) (h : RamanujanSelberg.Sat w ψ a) (hb : RamanujanSelberg.Sat w f.φ b) : a = b :=
  (ArtinGaloisProofs.b1_b91.satake_good_and_param_eq_of_mem_span hf hψ h0 h).2.symm.trans (ArtinGaloisProofs.b1_b91.mk_sat hf hb).2

end forms

end ArtinGaloisProofs.IsobaricFromComparison
