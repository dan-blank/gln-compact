import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.MonomialMatrices.Statement
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Finsupp.Multiset

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
namespace Ta
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
variable {V S S' : Type} [Fintype V] [CommRing S] [CommRing S'] {T : ℕ}

section Rep
variable {A N : Type} [NormedCommRing N] [CommRing A] [Algebra N A]
def Rep (N : Type) [NormedCommRing N] [Algebra N A] (Mo : Set A) (p : A) (B : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → N) (m : ι → A), (∀ i, m i ∈ Mo) ∧ p = ∑ i, c i • m i ∧ ∑ i, ‖c i‖ ≤ B
end Rep

end Ta
end HeightLimitLattices
