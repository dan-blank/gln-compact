import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.Statements
import AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Statement

noncomputable section

namespace PadicSections
namespace G
namespace InverseLimitStatements

open B FrattiniFrame LabelledGroupData DatumProjection LevelPointProjections

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def TrH {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] (l : ℕ) {n s : ℕ}
    {Q : Type} [Group Q] (S : Fin n → HPlace k L) (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k)
    (P : Fin s → HPlace k L) (S' : Fin n → HPlace k' L') (nuS' : towerGaloisGroup₂ k' L' A' l (Set.range S') →* Q)
    (ze' : k') (P' : Fin s → HPlace k' L') (thK : k ≃+* k') (thL : L ≃+* L') (th : A ≃+* A') :
    Prop :=
  (∀ c, thL (algebraMap k L c) = algebraMap k' L' (thK c)) ∧
  (∀ x, th (algebraMap L A x) = algebraMap L' A' (thL x)) ∧
  (∀ c (x : L), x ∈ (S c).1 ↔ thL x ∈ (S' c).1) ∧
  (∀ a (x : L), x ∈ (P a).1 ↔ thL x ∈ (P' a).1) ∧
  thK ze = ze' ∧
  ∃ q : Q, ∀ (g : towerGaloisGroup₂ k L A l (Set.range S)) (g' : towerGaloisGroup₂ k' L' A' l (Set.range S')),
    (∀ (y : twT k L A l (Set.range S)) (y' : twT k' L' A' l (Set.range S')),
      (y' : A') = th (y : A) → ((g' y' : twT _ _ _ _ _) : A') = th ((g y : twT _ _ _ _ _) : A)) →
    nuS' g' = q * nuS g * q⁻¹

end InverseLimitStatements
end G
end PadicSections
