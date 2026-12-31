import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.UnitRootPart
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.Main
import AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueRatio.LFunctionRationality
import AnabelianGeometry.Foundations.LFunctions.EulerProducts.Residue

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusPowerCocycle

open B CurveTraceFormula

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem powCoe (ph : RingAut (twT k L A l S)) (j : ℕ) : ⇑(ph ^ j) = (⇑ph)^[j] := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl

theorem powFrob {Q : ℕ} {ph : RingAut (twT k L A l S)} (h : twFrob Q ph) (j : ℕ) (hj : 1 ≤ j) :
    twFrob (Q ^ j) (ph ^ j) := by
  obtain ⟨⟨d, hd, hQ⟩, h2, h3, h4, h5, h6⟩ := h
  refine ⟨⟨d * j, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)),
    by rw [hQ, pow_mul]⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    induction j generalizing x with
    | zero => exact ⟨x, rfl⟩
    | succ j ih =>
      obtain ⟨y, hy⟩ := h2 x
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · exact ⟨y, by simpa using hy⟩
      obtain ⟨z, hz⟩ := ih hj' y
      exact ⟨z, by rw [pow_succ]; show (ph ^ j) (ph _) = _; rw [hy, hz]⟩
  · intro x
    induction j generalizing x with
    | zero => exact ⟨x, rfl⟩
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj'
      · obtain ⟨y, hy⟩ := h3 x
        exact ⟨y, by simpa using hy⟩
      obtain ⟨y, hy⟩ := ih hj' x
      obtain ⟨z, hz⟩ := h3 y
      exact ⟨z, by rw [pow_succ]; show ph.symm ((ph ^ j).symm _) = _; rw [hy, hz]⟩
  · intro c
    clear hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      show (ph ^ j) (ph _) = _
      rw [h4 c, map_pow, ih, ← pow_mul, ← pow_succ]
  · intro x
    refine (h5 x).subset ?_
    rintro y ⟨m, rfl⟩
    exact ⟨j * m, by rw [powCoe, ← Function.iterate_mul]⟩
  · intro W
    clear hj
    induction j generalizing W with
    | zero => exact Iff.rfl
    | succ j ih =>
      rw [ih W, h6 (W.comap (ph ^ j).toRingHom), ValuationSubring.comap_comap]
      rfl

end FrobeniusPowerCocycle
end G
end PadicSections
