import Mathlib
import AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

variable {K : Type} [Field K]

def IsCharacterCover {l : ℕ} [Fact l.Prime] (p : ℕ) (et : GK K →* (PadicAlgCl l)ˣ) (N : Subfield (Cl K)) :
    Prop :=
  constantExtensionSubfield p K ≤ N ∧ (∀ s : GK K, ∀ z ∈ N, s z ∈ N) ∧
    (∀ s ∈ GeometricGroupOfSubfield (constantExtensionSubfield p K), (∀ z ∈ N, s z = z) ↔ et s = 1) ∧
    ∃ T : Set (Cl K), T.Finite ∧
      N = Subfield.closure (Set.range (algebraMap K (Cl K)) ∪ (ClosureConstantField (K := K) p : Set (Cl K)) ∪ T)

theorem isCharacterCover_k {l : ℕ} [Fact l.Prime] {p : ℕ} {et : GK K →* (PadicAlgCl l)ˣ} {N : Subfield (Cl K)}
    (h : IsCharacterCover p et N) : ClosureConstantField (K := K) p ≤ N := (constantExtensionSubfield_k p K).trans h.1

def characterCoverAlgebra {p : ℕ} {N : Subfield (Cl K)} (h : constantExtensionSubfield p K ≤ N) : Algebra (constantExtensionSubfield p K) N :=
  (Subfield.inclusion h).toAlgebra

def coverValuationLiesOver {p : ℕ} {N : Subfield (Cl K)} (P' : ValuationSubring N) (P : ValuationSubring (constantExtensionSubfield p K)) :
    Prop :=
  ∀ z : Cl K, ∀ (hzL : z ∈ constantExtensionSubfield p K) (hzN : z ∈ N), (⟨z, hzN⟩ : N) ∈ P' ↔ (⟨z, hzL⟩ : constantExtensionSubfield p K) ∈ P

def CharacterIndexDescendsToCover : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ et : GK K →* (PadicAlgCl l)ˣ, IsOpen ((et.ker : Subgroup (GK K)) : Set (GK K)) →
    (∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1) →
    (∃ e : ℕ, ∀ g, et g ^ (p ^ e) = 1) →
  ∀ N : Subfield (Cl K), IsCharacterCover p et N →
  ∀ w w' : ValuationSubring (Cl K), w ≠ ⊤ → w' ≠ ⊤ →
    w.comap (algebraMap N (Cl K)) = w'.comap (algebraMap N (Cl K)) → valuationCharacterIndex p et w = valuationCharacterIndex p et w'

end FunctionFieldLFunctionRoots
end G
end PadicSections
