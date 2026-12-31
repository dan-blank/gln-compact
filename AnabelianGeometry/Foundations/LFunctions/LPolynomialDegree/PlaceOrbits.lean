import Mathlib
import AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs02
import AnabelianGeometry.Foundations.LFunctions.LPolynomialDegree.DegreeOfPlaces

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusOrbitSums

open KummerReductionSourceData HE

variable {k K : Type} [Field k] [Field K] [Algebra k K] {F : Type} [Field F]
  [Algebra (AlgebraicClosure k) F]

def Off (ι : K →+* F) (S : Set (ValuationSubring K)) : Type :=
  {V : B.HPlace (AlgebraicClosure k) F // V.1.comap ι ∉ S}

def Orb (ι : K →+* F) (S : Set (ValuationSubring K)) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) : Type :=
  Quot fun V W : Off (k := k) ι S => ∃ i : ℕ, (B.HPlace.push s)^[i] V.1 = W.1

def Hyp (p : ℕ) (k K : Type) [Field k] [Finite k] [CharP k p] [Field K] [Algebra k K]
    (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F] [Algebra (AlgebraicClosure k) F]
    (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) (b : K) : Prop :=
  B.IsFunField k K ∧ S.Finite ∧ S.Nonempty ∧ S ⊆ PlacesOverSubfield (K := K) k ∧ 1 ≤ n ∧
  ConstantBaseChange.IsConstantBaseChange k K (Nat.card k ^ n) F ι s ∧ b ≠ 0 ∧
  ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1

end FrobeniusOrbitSums
end G
end PadicSections
