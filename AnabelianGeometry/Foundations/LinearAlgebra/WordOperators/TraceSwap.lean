import Mathlib
import AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Defs
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Algebraicity
import AnabelianGeometry.Foundations.Valuations.NewtonBounds.Defs
import AnabelianGeometry.Foundations.LinearAlgebra.WordOperators.RepeatedWords

noncomputable section

namespace PadicSections
namespace G
namespace CutProductTraceSwap

open TruncatedWittModel

section words
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem ex_pre {α β : Type} (f : α → β) (u : List α) (y : List β) (h : y <:+: u.map f) :
    ∃ u' : List α, u'.map f = y := by
  obtain ⟨s, t, hst⟩ := h
  obtain ⟨l1, l2, -, h1, -⟩ := List.map_eq_append_iff.1 hst.symm
  obtain ⟨-, l4, -, -, h4⟩ := List.map_eq_append_iff.1 h1
  exact ⟨l4, h4⟩

end words

end CutProductTraceSwap
end G
end PadicSections
