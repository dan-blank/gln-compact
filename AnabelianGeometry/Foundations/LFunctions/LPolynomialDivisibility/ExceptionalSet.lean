import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open Polynomial KummerReductionSourceData HE

def Over (P : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], Src K → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Finite F] [CharP F p] (c : F),
    (∀ i, 1 ≤ i → i < p → c ^ (p ^ i) ≠ c) →
  ∀ (ka K' : Type) [Field ka] [Finite ka] [Field K'] [Algebra ka K'] [Algebra F K'],
    B.IsFunField ka K' → ∀ (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) j, KummerReductionHypotheses p c th j →
    ∀ (K'' : IntermediateField K' (Cl K')) (X : Src K''), SrcAx p X → KummerClassPullback th j K'' X →
      P p K'' X

def TeichmullerImageOfFiniteField {k : Type} [Field k] {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData k p) (Q : ℕ) :
    Set (PadicAlgCl p) := om.om '' {x | x ^ Q = x}

def SourceLPolynomialDegreeBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ S : Set (ValuationSubring K), S.Finite → S.Nonempty →
      S ⊆ PlacesOverSubfield (K := K) k → ∃ r : ℕ, ∀ (om : TeichmullerMapData k p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
          ∃ L : (PadicAlgCl p)[X], L.natDegree ≤ r ∧ Belongs (K := K) k om S (Nat.card k ^ n) b L

end SUnitExceptionalSet
end G
end PadicSections
