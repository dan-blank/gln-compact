import Mathlib
import AnabelianGeometry.Foundations.RigidGeometry.DworkTrace.Part02

noncomputable section

namespace PadicSections
namespace G
namespace BlkA3

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)} (hf : Facts om q Fs Fb) (κ : ℕ)
  (D0 : PsiSemilinearData.Dat (A0k om q κ Fs) q)
  (hc : ∀ r, D0.si (algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r)) =
    algebraMap (WittLevelRing om q κ)[X] (A0 (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (C r))
  (hy : D0.si (yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) ^ q)

include hc hy in
theorem iter_of (hD : D0.y = yA (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs)) (n : ℕ) (a : A0k om q κ Fs) :
    (PsiSemilinearData.psi (LevelFrobeniusLiftData om hf κ))^[n] (AdjoinRoot.of _ a) =
      AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) ((PsiSemilinearData.psi D0)^[n] a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, BlkA2.psi_of om hf κ D0 hc hy hD, ih]

omit [NeZero q] in
theorem filtration_decomposition_eq (N : ℕ) (m : Fin Fb.natDegree → LevelAdjoinRootRing om q κ Fs Fb)
    (hm : ∀ l, m l = levelAdjoinedRoot om q κ Fs Fb ^ (l : ℕ)) :
    LevelAlgebraFiltration om q κ Fs Fb N = ⨆ l, (PoleOrderFiltrationStep (WittLevelRing om q κ) (TeichmullerLiftedPoints om q κ Fs) N).map
      ((LinearMap.toSpanSingleton (A0k om q κ Fs) (LevelAdjoinRootRing om q κ Fs Fb) (m l)).restrictScalars (WittLevelRing om q κ)) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, hc, l, hl, rfl⟩
    refine Submodule.mem_iSup_of_mem ⟨l, hl⟩ ⟨c, hc, ?_⟩
    simp only [LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, hm, Algebra.smul_def]
    rfl
  · refine iSup_le fun l => ?_
    rintro _ ⟨c, hc, rfl⟩
    refine Submodule.subset_span ⟨c, hc, l, l.2, ?_⟩
    simp only [LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, hm, Algebra.smul_def]
    rfl

end BlkA3
end G
end PadicSections
