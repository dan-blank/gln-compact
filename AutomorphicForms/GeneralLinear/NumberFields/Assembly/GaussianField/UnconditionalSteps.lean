import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart02
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NumberFieldSteps
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import GaussianModel.SteinbergForms.TrueCovers.Statement.Exponents

open NumberField IsDedekindDomain Filter Topology Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate InnerProductSpace

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Steinberg
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry rA)

def Cyc {R : Type} [CommRing R] (σ : R →+* R) (m r : ℕ) : Prop := 0 < r ∧ σ ^ r = 1 ∧ ∃ (J : ℕ) (θ : R),
  {I : Ideal R | I.IsMaximal}.encard ≤ J ∧ IsUnit ((J * m * r).factorial : R) ∧ ∀ j, 0 < j → j < r → IsUnit (θ - (σ ^ j) θ)
section
variable {k : Type} [Field k] [NumberField k] (K : Type) [Field K] [NumberField K] [Algebra k K]
def Splits (v : Pl k) : Prop := ∀ w : Pl K, w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 k) = 1
end
def sysOf {k : Type} [Field k] [NumberField k] {m : ℕ} (α : Pl k → Fin m → ℂ) : Sys k := fun v => Finset.univ.val.map (α v)
def AutomorphyOverRat : Prop := ∀ (L : GaussianFoundations.Lin) [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L), LanglandsGroupTheory.Equipped L →
  ∀ γ : Sys ℚ, LanglandsGroupTheory.Represents Θ γ → IsWeaklyAutomorphic γ
end GeneralLinearForms.NoTransfers
