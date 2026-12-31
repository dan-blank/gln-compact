import Mathlib
import ZilberPink.ModularEffective.Relations.GenericPoint
import ZilberPink.Tori.Lemmas
import ZilberPink.ModularTori.RanksUltrapowersLatticesArcs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open MvPolynomial Finset
open ZilberPinkTori (td)

noncomputable section

namespace R

variable {k F ι : Type} [Field k] [Field F] [Algebra k F]

theorem basis [Fintype ι] (x : ι → F) : ∃ I : Finset ι, I.card = td k x ∧ AlgebraicIndependent k (fun i : I => x i) ∧
    ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range fun i : I => x i)) (x i) := ZilberPinkTori.P3.B4_holds.2.2.2 k F ι x

theorem transcendenceDegree_mono {κ : Type} [Fintype κ] {x : ι → F} {g : κ → F} (h : ∀ i, x i ∈ ModularTori.RanksUltrapowersArcs.clF k (Set.range g)) :
    td k x ≤ td k g := by
  obtain ⟨I, a, -, b⟩ := basis (k := k) g
  exact (ModularTori.RanksUltrapowersArcs.trdeg_le_card_of_mem_closure x (fun i : I => g i) fun i => ModularTori.RanksUltrapowersArcs.algClosureIn_le_of_subset
    (Set.range_subset_iff.2 fun j => ModularTori.RanksUltrapowersArcs.mem_algClosureIn_iff.2 (b j)) (h i)).trans_eq ((Fintype.card_coe I).trans a)

end R

open R

end

end ModularEffective
