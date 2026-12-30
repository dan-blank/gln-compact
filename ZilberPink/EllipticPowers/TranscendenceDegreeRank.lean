import Mathlib
import ZilberPink.Modular.AxSchanuel.Rank
import ZilberPink.Tori.Lemmas
import ZilberPink.EllipticPowers.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticPowers.TranscendenceDegreeRank

open Filter Topology ZilberPinkModularCurves IsogenyEstimate
open ZilberPinkModular.Z (hyp)
open ZilberPinkTori (td st tdS dg hS)

noncomputable section

theorem coe_trdeg_eq_rank {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((td C x : ℕ) : ℕ∞) = ZilberPinkModular.rk C (Set.range x) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _))

theorem trdeg_le_of_isAlgebraic {C F ι κ : Type} [Field C] [Field F] [Algebra C F] [Finite ι] [Finite κ] (c : κ → F)
    (P : ι → F) (h : ∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range P)) (c l)) : td C c ≤ td C P := by
  have h1 := ZilberPinkModular.S.R1Rank.R1b_holds C F (Set.range c) (Set.range P) (by rintro _ ⟨l, rfl⟩; exact h l)
  have h2 : ((td C c : ℕ) : ℕ∞) ≤ (td C P : ℕ) := by
    rw [coe_trdeg_eq_rank, coe_trdeg_eq_rank, ← h1]
    exact (AlgebraicIndependent.matroid C F).eRk_mono Set.subset_union_left
  exact_mod_cast h2

variable {E : LegendreCurveWithLattice} {s : ℕ} {κ : Fin s → ℂ}

end

end EllipticPowers.TranscendenceDegreeRank
