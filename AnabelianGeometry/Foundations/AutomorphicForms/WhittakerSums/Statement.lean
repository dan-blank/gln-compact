import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

variable (ka) in
def dvF (a : K) : B.HDiv ka K :=
  if h : ∃ D : B.HDiv ka K, B.IsDivOf ka K a D then h.choose else 0

def ideleComponentFamily (x : Ide ka K) : B.HPlace ka K → K := fun V => ((x : B.HPlace ka K → Kˣ) V : K)

def IsRep (D : B.HDiv ka K) (R : Finset (B.HPlace ka K → K)) : Prop :=
  (∀ ξ ∈ R, ξ ∈ PadicSections.K.RepartitionSpace ka K) ∧ ∀ ξ ∈ PadicSections.K.RepartitionSpace ka K,
    ∃! ρ, ρ ∈ R ∧ ∃ f : K, ξ - ρ - PadicSections.K.PrincipalRepartition ka f ∈ PadicSections.K.RrA D

end FunctionFieldLFunctionRoots
end G
end PadicSections
