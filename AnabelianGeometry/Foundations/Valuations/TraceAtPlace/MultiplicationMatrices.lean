import AnabelianGeometry.Foundations.ClassFieldTheory.ArtinSchreierCharacter.TraceStatements
import AnabelianGeometry.Foundations.Adeles.LevelNorm.NormResidueDefs

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

def adjoinGenSubConst {ka K : Type} [Field ka] [Field K] [Algebra ka K] (a : K) (c : ka) :
    IntermediateField.adjoin ka ({a} : Set K) :=
  IntermediateField.AdjoinSimple.gen ka a - algebraMap ka _ c

def RationalPlaceBelowZero : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (a : K), Transcendental ka a → ∀ (c : ka) (D : B.HDiv ka K), B.IsDivOf ka K (a - algebraMap ka K c) D →
  ∀ x0, 0 < D x0 →
    FiniteDimensional (IntermediateField.adjoin ka ({a} : Set K)) K ∧
    (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c) < 1 ∧
    (∀ y, (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y < 1 →
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation y ≤
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation (adjoinGenSubConst a c)) ∧
    (∀ x : B.HPlace ka K, 0 < D x ↔ x.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) =
      x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)) ∧
    (∀ y ∈ x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K), ∃ c' : ka,
      (x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K)).valuation
        (y - algebraMap ka _ c') < 1) ∧
    (∀ V : ValuationSubring K, V.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) =
      x0.1.comap (algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K) → V ≠ ⊤) ∧
    ∑ x ∈ D.support.filter (fun x => 0 < D x), D x * (x.deg : ℤ) =
      Module.finrank (IntermediateField.adjoin ka ({a} : Set K)) K
