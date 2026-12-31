import ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Functoriality.Statements.Statements.AutomorphicRepresentations.Main
import Functoriality.Statements.Statements.AutomorphicRepresentations.TemperednessRigidity
import Functoriality.Statements.Statements.LocalLanglands.Consistency
import Functoriality.Statements.Statements.LocalLanglands.Tempered
import Functoriality.Statements.Statements.CompletedLFunctions.DedekindConjecture
import Functoriality.Statements.Statements.LocalLanglands.FactorsOfPairs
import Functoriality.Statements.AutomorphicForms.Cuspidality.SatakeStatement
import Functoriality.Statements.ArchimedeanParameters.CombinedStatement
set_option autoImplicit false
open NumberField Filter ArtinSoluble ArtinSoluble.Z
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
def Lent : Prop := AutomorphicRepresentation.Functoriality ∧ AutomorphicRepresentation.AllChecks ∧ AutomorphicRepresentation.TemperednessAndRigidity ∧ (LocalCorrespondence.LLC ∧ LocalCorrespondence.Checks ∧ LocalCorrespondence.Harmonic ∧ LocalCorrespondence.Further) ∧
  TransferCuspidality.Main ∧ (ArchimedeanLanglandsParameter.ArchimedeanReciprocityForForms ∧ ArchimedeanLanglandsParameter.ArchimedeanReciprocityForReps) ∧ CompletedLFunctionResults.Main ∧ CompletedLFunctionResults.Complements ∧ CompletedLFunctionResults.ArtinPoleAndDedekindConjecture
structure IsRepOf (r : LocalCorrespondence.Rec) (π : Form) (ρ : AutomorphicRepresentation.Rep π.K π.f.n) (φ : AutomorphicRepresentation.Fam π.K π.f.n) : Prop where
  cusp : ρ.Cuspidal
  unit : ρ.Unitary
  par : ρ.Rec r φ
  sat : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w π.f.φ a ∧ ρ.HasSatakeParameters w a
  fin : ∀ w V, π.IsPar w V ↔ V.Iso (φ.fin w)
  inf : ∀ σ : π.K →+* ℂ, ∃ (l : Fin π.f.n → ℤ) (u : Fin π.f.n → ℂ),
    (∀ l' u', Module.finrank ℂ (CompletedLFunctionResults.wt (φ.inf σ) l' u') = {i | l i = l' ∧ u i = u'}.ncard) ∧
    Finset.univ.val.map (fun i => u i + l i / 2) = (π.weights σ).val.map (fun k : ℤ => (k : ℂ) - π.x) ∧
    Finset.univ.val.map (fun i => u i - l i / 2) =
      (π.weights ((starRingEnd ℂ).comp σ)).val.map fun k : ℤ => (k : ℂ) - π.x
def Link : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ π : Form, IsOverTotallyComplexField π → ∃ ρ φ, IsRepOf r π ρ φ
def FinitePartCuspidalRealisation : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ π : Form, ∃ (ρ : AutomorphicRepresentation.Rep π.K π.f.n) (φ : AutomorphicRepresentation.Fam π.K π.f.n), ρ.Cuspidal ∧
  ρ.Unitary ∧ ρ.Rec r φ ∧ (∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat w π.f.φ a ∧ ρ.HasSatakeParameters w a) ∧ ∀ w V, π.IsPar w V ↔ V.Iso (φ.fin w)
def FiniteFactorAgreementImplication : Prop := Lent → FinitePartCuspidalRealisation
def LinkOfFinitePart : Prop := Lent → FinitePartCuspidalRealisation → Link
def LocWellN : Prop := Lent → FinitePartCuspidalRealisation → Link → LocWell
def FunctionalEquationOfLink : Prop := Lent → Link → LocWell → CriticalFormFunctionalEquation
def ExactN : Prop := Lent → Link → AvatarLocalAgreement → InductionBaseChangeExact
end ArtinGalois.ZZ
