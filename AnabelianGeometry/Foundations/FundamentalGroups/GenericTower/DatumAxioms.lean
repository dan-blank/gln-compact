import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.Axioms

noncomputable section

namespace PadicSections
namespace G

open B

def twTowHyp (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) : Prop :=
  IsAlgClosed k ∧ PadicSections.V.IsAlgebraicOverFiniteField k ∧ IsFunField k L ∧ IsAlgClosed A ∧ Algebra.IsAlgebraic L A ∧
    l.Prime ∧ (l : k) ≠ 0 ∧ twHypS S

def twRoots (k : Type) [Field k] (l : ℕ) (z : ℕ → k) : Prop :=
  ∀ a : ℕ, IsPrimitiveRoot (z a) (l ^ a) ∧ z (a + 1) ^ l = z a

def twCan {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} (z : ℕ → k) (W : towerPlace k L A l S) (si : towerGaloisGroup₂ k L A l S) : Prop :=
  si ∈ twStab W ∧ ∀ V : HPlace k L, W.1.comap (algebraMap L _) = V.1 → ∀ t : L, IsUnif V t →
    ∀ (a : ℕ) (m : ℤ) (y : twT k L A l S), y ≠ 0 →
      W.1.valuation (y ^ (l ^ a) * algebraMap L _ t ^ (-m)) = 1 →
      W.1.valuation (si y / y - algebraMap L _ (algebraMap k L (z a)) ^ m) < 1

end G
end PadicSections

end
