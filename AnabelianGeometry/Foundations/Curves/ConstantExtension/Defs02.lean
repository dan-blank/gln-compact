import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.GaloisAction
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open KummerReductionSourceData HE

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F]

open Classical in
def residueValue (V : B.HPlace kb F) (f : F) : kb :=
  if h : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 then Classical.choose h else 0

def IsConstantBaseChange (k K : Type) [Field k] [Field K] [Algebra k K] (Q : ℕ) (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F) : Prop :=
  (∀ a : k, ι (algebraMap k K a) = algebraMap (AlgebraicClosure k) F (algebraMap k _ a)) ∧
  Algebra.adjoin (AlgebraicClosure k) (Set.range ι) = ⊤ ∧
  (∀ x : K, s.σ (ι x) = ι x) ∧
  ∀ a : AlgebraicClosure k, s.σ (algebraMap _ F a) = algebraMap _ F a ^ Q

def ConstantBaseChangeExists : Prop :=
  ∀ (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K], B.IsFunField k K →
    ∀ n : ℕ, 1 ≤ n → ∃ (F : Type) (_ : Field F) (_ : Algebra (AlgebraicClosure k) F) (ι : K →+* F)
      (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F), IsConstantBaseChange k K (Nat.card k ^ n) F ι s

end ConstantBaseChange
end G
end PadicSections
