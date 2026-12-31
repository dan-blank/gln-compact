import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.OrdinaryPlaces.Statements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def FrobEx : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
    ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∃ g : HE.GK K, HE.FrobAt g w

def LiftEx : Prop :=
  ∀ (K : Type) [Field K] (s : ValuationSubring K), ∃ w : ValuationSubring (HE.Cl K), HE.below w = s

def PsiEx : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (ka : Type) [Field ka] [Finite ka], ∃ ψ : AddChar ka (EllAdicAlgClosure l), ψ ≠ 1

def ConstantsMemValuationRing : Prop :=
  ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (s : ValuationSubring K)
    (c : ka), algebraMap ka K c ∈ s

end FunctionFieldLFunctionRoots
end G
end PadicSections
