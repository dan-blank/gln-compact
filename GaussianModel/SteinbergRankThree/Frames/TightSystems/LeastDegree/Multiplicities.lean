import GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs
import GaussianModel.SteinbergRankThree.Frames.Defs
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.Basic
import GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.StackInclusions
import GaussianModel.SteinbergRankThree.Frames.Degrees.Basic
import GaussianModel.SteinbergRankThree.Frames.Inclusions.Basic
import GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

namespace Maass.Sys
open GaussianFoundations GaussianFoundations.Galois Lin.Sub SteinbergRankThree Hulls

theorem Over.exists_small {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {Y : Sys Ω} {L ε : ℝ} (y : Y.Over k F) (r : k.Rich) (le : k ≤ F)
    (l : 0 < L) (e : 0 ≤ ε) (e1 : ε ≤ 1) (lo : (1 - ε) * L ≤ Y.hull k L) (hi : Y.hull k (4 * L) ≤ (1 + ε) * L) :
    ∃ N A, (sys N A).Over k F ∧ A ≤ N ∧ Into k ε Y (sys N A) ∧ rk N ≤ (1 + ε) * L * exc N A := by
  obtain ⟨N, A, rfl⟩ := Y.exists_rep
  obtain ⟨n, a, p⟩ := over_sys.1 y
  have m := isMinimiser n (Λ := 4 * L) (by positivity) A
  generalize minimiser k _ N A = D at m
  obtain ⟨f, c, ker⟩ : ∃ f : Ω.Map Unit Unit, k f.graph ∧ f.ker = D :=
    let ⟨C, c, i⟩ := r.exists_isCompl (Nullstellensatz.Constants.le_baseConstantPart m.mem); ⟨projAlong i.symm, hasMap_projAlong _ c m.mem, ker_projAlong _⟩
  rw [hull_sys, le_div_iff₀ p] at lo
  rw [hull_sys, div_le_iff₀ p] at hi
  have share : 3 * exc D A ≤ 2 * ε * exc N A := le_of_mul_le_mul_left (by linarith [m.tangent l.le]) l
  have rank : exc (f.image N) (f.image (N ⊓ A)) = exc N A - exc D A := by
    rw [Including.excess_image_eq_excess_preimage₄, f.preimage_image, ker, exc_sup_eq_sub_of_le m.le, excess_self_inf₃, excess_inf_right_of_le₂ m.le]
  have z := exc_nonneg D A
  have pos : 0 < exc (f.image N) (f.image (N ⊓ A)) := by nlinarith
  refine ⟨f.image N, f.image (N ⊓ A), over_sys.2 ⟨Class.relImage _ c n, Class.relImage _ (le c) (F.inf (le n) a), pos⟩, f.image_mono inf_le_left,
    (into_of_map (ε := ε) (δ := 0) r pos c le_rfl ?_ (by linarith) le_rfl).mono (by simp), ?_⟩
  · rw [f.preimage_image, ker, inf_of_le_right (sup_le inf_le_left m.le), dist_of_le le_sup_left, sup_comm, ← exc, excess_inf_right_of_le₂ m.le]
    nlinarith
  · rw [rank, f.rk_image, ker]
    nlinarith [m.eq, mul_nonneg l.le z]

end Maass.Sys
