import Mathlib
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)
open LocalCorrespondence (lf)
set_option genInjectivity false
set_option genSizeOf false
variable {B : Base} {D : Datum B} {c : Coef B}

def ForAllSphericalCuspForms (P : ∀ (K : Fld) [NumberField K] (n : ℕ), (RamanujanSelberg.G K n → ℂ) → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] (n : ℕ) (φ : RamanujanSelberg.G K n → ℂ), 0 < n → IsAlmostSphericalCuspForm φ → P K n φ
def NonzeroMembersCuspidalSameSpace : Prop := ForAllSphericalCuspForms fun _ _ _ φ => ∀ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 → IsAlmostSphericalCuspForm ψ ∧ ArtinGalois.Aut.SatakeSpan ψ = ArtinGalois.Aut.SatakeSpan φ
def LocalParameterExistsUnique : Prop := ForAllSphericalCuspForms fun _ _ _ φ => ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w, (∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V) ∧
  ∀ V V', ArtinGalois.Aut.HasFiniteLocalParameter r w φ V → ArtinGalois.Aut.HasFiniteLocalParameter r w φ V' → LocalCorrespondence.WD.Iso V V'
def SatakeIffUnramifiedParameter : Prop := ForAllSphericalCuspForms fun _ _ _ φ => ∀ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r → ∀ w V a, ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
  (SatAt w φ a ↔ V.Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a)
def UniqueComplexParameter₂ : Prop := ForAllSphericalCuspForms fun K _ _ φ => ∀ (w : InfinitePlace K) (hw : w.IsComplex), ∃! P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P
def ExistsSphericalCuspVector : Prop := ForAllSphericalCuspForms fun _ _ _ φ => ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, IsAlmostSphericalCuspForm ψ ∧ ∀ w a, SatAt w φ a → RamanujanSelberg.Sat w ψ a
def LocalParametersOfSameSpace : Prop := NonzeroMembersCuspidalSameSpace → LocalParameterExistsUnique ∧ SatakeIffUnramifiedParameter
def SphericalVectorOfLocalParameters : Prop := NonzeroMembersCuspidalSameSpace → LocalParameterExistsUnique → SatakeIffUnramifiedParameter → ExistsSphericalCuspVector
def StrongMultiplicityOneOfParameters : Prop := LocalParameterExistsUnique → SatakeIffUnramifiedParameter → UniqueComplexParameter₂ → ExistsSphericalCuspVector → StrongMultiplicityOneHypothesis
end ArtinGalois.Fam
