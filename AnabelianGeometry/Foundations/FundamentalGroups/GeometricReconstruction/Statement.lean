import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GeometricReconstruction.Defs

noncomputable section

namespace PadicSections
namespace G

open B

def towerPairHypotheses (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ fullTowerHypotheses p l k L A ∧ fullTowerHypotheses p l k' L' A' ∧
    fullTowerPreservesInertia al ∧ fullTowerPreservesGenusTorsion p al

def isEquivariantTowerIso {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}
    (al : fullTowerGaloisGroup k L A l ≃ₜ* fullTowerGaloisGroup k' L' A' l) (th : maximalProLExtension k L A l ≃+* maximalProLExtension k' L' A' l) : Prop :=
  (∀ c : k, ∃ c' : k', th (algebraMap L _ (algebraMap k L c)) = algebraMap L' _ (algebraMap k' L' c')) ∧
  (∀ c' : k', ∃ c : k, th (algebraMap L _ (algebraMap k L c)) = algebraMap L' _ (algebraMap k' L' c')) ∧
  ∀ (g : fullTowerGaloisGroup k L A l) (x : maximalProLExtension k L A l), al g (th x) = th (g x)

end G
end PadicSections

end
