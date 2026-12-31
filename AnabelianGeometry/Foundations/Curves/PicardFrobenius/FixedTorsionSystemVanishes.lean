import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.AutomorphismsPreserveDegree

namespace PadicSections
namespace G

def FixedTorsionSystemVanishes : Prop :=
  ∀ (l : ℕ), l.Prime → ∀ (kb F : Type) [Field kb] [Field F] [Algebra kb F],
    IsAlgClosed kb → B.IsFunField kb F →
    ∀ (q : ℕ) (s : B.ConstantPreservingAut₃ kb F), (∃ d : ℕ, 1 ≤ d ∧ q = ringChar kb ^ d) →
      (∀ a : kb, s.σ (algebraMap kb F a) = algebraMap kb F a ^ q) →
      (∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) →
      ∀ x : ℕ → B.PicardZero kb F, (∀ c, (l ^ c) • x c = 0) → (∀ c, l • x (c + 1) = x c) →
        (∀ c, B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} s (x c) = x c) → ∀ c, x c = 0

end G
end PadicSections
