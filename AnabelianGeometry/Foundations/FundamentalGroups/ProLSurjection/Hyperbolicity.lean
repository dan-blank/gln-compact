import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.Curves.ProjectiveLine.LinearPrimes
import AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.GaussRingReduction

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncGenusZero RatFuncLinearPrimes

variable {k : Type} [Field k]

theorem projLinePlace_valuation_lt_one_iff (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    (pl o).1.valuation x < 1 ↔ wv o x < 1 :=
  (pl_valuation_isEquiv_wv o).lt_one_iff_lt_one

theorem one_lt_projLinePlace_valuation_iff (o : Option (HeightOneSpectrum k[X])) (x : RatFunc k) :
    1 < (pl o).1.valuation x ↔ 1 < wv o x :=
  (pl_valuation_isEquiv_wv o).one_lt_iff_one_lt

def pointToPlace : Option k → Option (HeightOneSpectrum k[X])
  | some c => some (ue c)
  | none => none

theorem overPt_iff_eq_pointToPlace (x : Option k) (o : Option (HeightOneSpectrum k[X])) :
    OverPt x (pl o) ↔ o = pointToPlace x := by
  cases x with
  | some c =>
    show (pl o).1.valuation (RatFunc.X - algebraMap k (RatFunc k) c) < 1 ↔ _
    rw [projLinePlace_valuation_lt_one_iff, RatFunc.algebraMap_eq_C]
    cases o with
    | none =>
      simp only [pointToPlace, reduceCtorEq, iff_false, not_lt]
      rw [wv_none_X_sub_C]
      exact le_of_lt (by decide)
    | some u =>
      simp only [pointToPlace, Option.some.injEq]
      constructor
      · intro h; exact (wv_some_X_sub_C_ne_one_iff u c).1 (ne_of_lt h)
      · rintro rfl; rw [wv_ue_X_sub_C_self]; exact e1_lt
  | none =>
    show 1 < (pl o).1.valuation RatFunc.X ↔ _
    rw [one_lt_projLinePlace_valuation_iff]
    cases o with
    | none =>
      simp only [pointToPlace, iff_true]
      have := wv_none_X_sub_C (k := k) 0
      simp only [map_zero, sub_zero] at this
      rw [this]; decide
    | some u =>
      simp only [pointToPlace, reduceCtorEq, iff_false, not_lt]
      have : (RatFunc.X : RatFunc k) = algebraMap k[X] (RatFunc k) X := RatFunc.algebraMap_X.symm
      rw [this]
      exact wv_some_polynomial_le_one u X

theorem pointToPlace_inj : Function.Injective (pointToPlace (k := k)) := by
  intro x y h
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => exact absurd h (by simp [pointToPlace])
  | some c => cases y with
    | none => exact absurd h (by simp [pointToPlace])
    | some c' =>
      simp only [pointToPlace, Option.some.injEq] at h
      have hmem : (X - C c : k[X]) ∈ (ue c').asIdeal := by
        rw [← h]; exact Ideal.subset_span (Set.mem_singleton _)
      have hd : (X - C c' : k[X]) ∣ X - C c := Ideal.mem_span_singleton.mp hmem
      rw [dvd_iff_isRoot] at hd
      simp [sub_eq_zero] at hd
      rw [hd]

end HR
end G
end PadicSections
