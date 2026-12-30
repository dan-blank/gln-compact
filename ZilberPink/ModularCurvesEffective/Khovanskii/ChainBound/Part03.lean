import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K

open Metric Set

theorem K5.glue {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set X}
    {H : X → V} {v d : V} {a b c : ℝ} {σ σ' : ℝ → X} (h : Lift U H v d a b σ) (h' : Lift U H v d b c σ')
    (e : σ b = σ' b) : Lift U H v d a c fun t => if t ≤ b then σ t else σ' t :=
  ⟨((h.1.congr fun t ht => if_pos ht.2).union_of_isClosed (h'.1.congr fun t ht => by
      rcases ht.1.eq_or_lt with rfl | h1
      exacts [(if_pos le_rfl).trans e, if_neg h1.not_ge]) isClosed_Icc isClosed_Icc).mono
    Icc_subset_Icc_union_Icc, fun t ht => by
      beta_reduce
      split_ifs with h1
      exacts [h.2 t ⟨ht.1, h1⟩, h'.2 t ⟨le_of_not_ge h1, ht.2⟩]⟩

end ModularCurvesEffective.K
