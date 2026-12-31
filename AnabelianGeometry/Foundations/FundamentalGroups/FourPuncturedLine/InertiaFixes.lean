import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.ConstantsAreUnits

noncomputable section

namespace PadicSections
namespace G
namespace BranchRootInertia

open IntermediateField HE KummerReductionSourceData

variable {F : Type} [Field F]

theorem X_ne_C (a : F) : (RatFunc.X : RatFunc F) ≠ RatFunc.C a := by
  intro h
  have := congrArg RatFunc.intDegree h
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

theorem exists_fF_eq_algebraMap_ne_zero (c : F) (w : Fin 3) : ∃ r : RatFunc F, r ≠ 0 ∧
    fF c w = algebraMap (RatFunc F) (Cl (RatFunc F)) r := by
  fin_cases w
  · exact ⟨RatFunc.X, RatFunc.X_ne_zero, rfl⟩
  · refine ⟨RatFunc.X - 1, ?_, ?_⟩
    · intro h
      apply X_ne_C (1 : F)
      rw [map_one]; exact sub_eq_zero.mp h
    · show ratFuncVariableInClosure - 1 = _
      rw [map_sub, map_one]; rfl
  · refine ⟨RatFunc.X - RatFunc.C c, ?_, ?_⟩
    · intro h
      exact X_ne_C c (sub_eq_zero.mp h)
    · show ratFuncVariableInClosure - algebraMap F (Cl (RatFunc F)) c = _
      rw [map_sub, IsScalarTower.algebraMap_apply F (RatFunc F) (Cl (RatFunc F)),
        RatFunc.algebraMap_eq_C]
      rfl

section Root

variable (p : ℕ) (hp : p.Prime) [Finite F] [CharP F p] (c : F) (N : ℕ) (hN : 1 ≤ N)
  (hpN : ¬ p ∣ N) (w0 : Fin 3) (y : Cl (RatFunc F)) (hy : y ^ N = fF c w0)
include hN hy

theorem y_ne : y ≠ 0 := by
  intro h0
  obtain ⟨r, hr, he⟩ := exists_fF_eq_algebraMap_ne_zero c w0
  rw [h0, zero_pow (by omega), he] at hy
  exact hr ((map_eq_zero _).mp hy.symm)

theorem ratio_pow (g : GK (RatFunc F)) : (g y / y) ^ N = 1 := by
  have hy0 := y_ne c N hN w0 y hy
  obtain ⟨r, -, he⟩ := exists_fF_eq_algebraMap_ne_zero c w0
  rw [div_pow, ← map_pow, hy, he, AlgEquiv.commutes, div_self]
  rw [← he, ← hy]; exact pow_ne_zero _ hy0

end Root

end BranchRootInertia
end G
end PadicSections
