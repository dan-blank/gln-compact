import Mathlib
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.ExceptionalSet

noncomputable section

namespace PadicSections
namespace G
namespace CharacterLPolynomial

open Polynomial KummerReductionSourceData HE

def placeSetDegree (k : Type) [Field k] {K : Type} [Field K] [Algebra k K] (S : Set (ValuationSubring K)) : ℕ :=
  ∑ᶠ (P : B.HPlace k K) (_ : P.1 ∈ S), P.deg

def RamifiedSUnitLPolynomialBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K],
    B.IsFunField k K → ∀ g : ℤ, B.IsGenus k K g → ∀ S : Set (ValuationSubring K), S.Finite →
      S.Nonempty → S ⊆ PlacesOverSubfield (K := K) k → ∀ (om : TeichmullerMapData k p) (n : ℕ), 1 ≤ n →
        ∀ b : K, b ≠ 0 → (∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) →
          (∃ v ∈ S, ¬ ∃ y : K, v.valuation b = v.valuation y ^ (Nat.card k ^ n - 1)) →
          ∃ L : (PadicAlgCl p)[X], (L.natDegree : ℤ) ≤ 2 * g - 2 + placeSetDegree k S ∧
            Belongs (K := K) k om S (Nat.card k ^ n) b L ∧
            (L.coeffs : Set (PadicAlgCl p)) ⊆ Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om (Nat.card k ^ n))

def FunctionFieldHasGenus : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K], B.IsFunField k K →
    ∃ g : ℤ, B.IsGenus k K g

theorem h1_of (hg : RamifiedSUnitLPolynomialBound) (he : FunctionFieldHasGenus) : SUnitExceptionalSet.SourceLPolynomialDegreeBound := by
  intro p _ k K _ _ _ _ _ hK S hSf hSn hSP
  obtain ⟨g, hg'⟩ := he k K hK
  refine ⟨(2 * g - 2 + placeSetDegree k S).toNat, fun om n hn b hb hbS hram => ?_⟩
  obtain ⟨L, hL, hB, -⟩ := hg p k K hK g hg' S hSf hSn hSP om n hn b hb hbS hram
  exact ⟨L, by omega, hB⟩

end CharacterLPolynomial
end G
end PadicSections
