import Mathlib
import AnabelianGeometry.Foundations.Curves.IntegralModel.Defs
import AnabelianGeometry.Foundations.Curves.IntegralModel.PrimitiveElement

noncomputable section

namespace PadicSections
namespace G
namespace IntegralModelMain

open Polynomial KummerReductionSourceData IntermediateField WittFunctionFieldModel

theorem loc {k K : Type} [Field k] [Field K] [Algebra k K] (O : Subring K) (y e th : K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (hy : y ∈ O) (he : e ∈ O) (hth : th ∈ O)
    (hei : e * e⁻¹ = 1) :
    ∀ a ∈ Algebra.adjoin k ({y, e⁻¹, th} : Set K), ∃ N : ℕ, e ^ N * a ∈ O := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simpa using hy⟩
    · exact ⟨1, by rw [pow_one, hei]; exact O.one_mem⟩
    · exact ⟨0, by simpa using hth⟩
  | algebraMap r => exact ⟨0, by simpa using hk r⟩
  | add x1 x2 _ _ h1 h2 =>
    obtain ⟨N1, h1⟩ := h1
    obtain ⟨N2, h2⟩ := h2
    refine ⟨N1 + N2, ?_⟩
    have h3 : e ^ (N1 + N2) * (x1 + x2) = e ^ N2 * (e ^ N1 * x1) + e ^ N1 * (e ^ N2 * x2) := by
      ring
    rw [h3]
    exact O.add_mem (O.mul_mem (O.pow_mem he _) h1) (O.mul_mem (O.pow_mem he _) h2)
  | mul x1 x2 _ _ h1 h2 =>
    obtain ⟨N1, h1⟩ := h1
    obtain ⟨N2, h2⟩ := h2
    refine ⟨N1 + N2, ?_⟩
    have h3 : e ^ (N1 + N2) * (x1 * x2) = (e ^ N1 * x1) * (e ^ N2 * x2) := by ring
    rw [h3]
    exact O.mul_mem h1 h2

end IntegralModelMain
end G
end PadicSections
