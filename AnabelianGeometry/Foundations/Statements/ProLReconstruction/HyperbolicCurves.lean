import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

def inertiaSet (F L : Type) [Field F] [Field L] [Algebra F L] (W : ValuationSubring L) :
    Set (L ≃ₐ[F] L) :=
  {σ | (∀ a : L, σ a ∈ W ↔ a ∈ W) ∧ ∀ a : L, a ∈ W → W.valuation (σ a - a) < 1}

def hcOverS {ka K : Type} [Field ka] [Field K] [Algebra ka K] (L : Type) [Field L] [Algebra K L]
    (S : Finset (B.HPlace ka K)) (W : ValuationSubring L) : Prop :=
  ∃ V ∈ S, W.comap (algebraMap K L) = V.1

noncomputable def hcDegS {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) : ℤ :=
  ∑ V ∈ S, (V.deg : ℤ)

def hcUnramOff (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (S : Finset (B.HPlace ka K)) (E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K)) : Prop :=
  ∀ W : ValuationSubring E, W ≠ ⊤ → ¬ hcOverS E S W → inertiaSet (ConstantFieldCompositum₃ ka K) E W = {1}

noncomputable def hcProL (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) :=
  ⨆ E : {E : IntermediateField (ConstantFieldCompositum₃ ka K) (AlgebraicClosure K) //
      FiniteDimensional (ConstantFieldCompositum₃ ka K) E ∧ IsGalois (ConstantFieldCompositum₃ ka K) E ∧
        (∃ a : ℕ, Module.finrank (ConstantFieldCompositum₃ ka K) E = l ^ a) ∧ hcUnramOff ka K S E}, E.1

noncomputable abbrev hcM (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (l : ℕ)
    (S : Finset (B.HPlace ka K)) : IntermediateField K (AlgebraicClosure K) :=
  (hcProL ka K l S).restrictScalars K

end G

end PadicSections
