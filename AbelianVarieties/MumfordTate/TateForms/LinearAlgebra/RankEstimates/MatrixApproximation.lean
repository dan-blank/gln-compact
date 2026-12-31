import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RankLemmas
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.RelativeBounds

open Matrix Fintype
open scoped Kronecker

noncomputable section
namespace MumfordTateTateForms.N
variable {ι Q P I L : Type} [Fintype ι] [DecidableEq ι] [Fintype Q] [DecidableEq Q] [Fintype P] [Fintype I] [Field L]

theorem exists_isUnit_add_rank_le {k : Type} [Field k] (A : Matrix ι ι k) : ∃ B : Matrix ι ι k, IsUnit (A + B) ∧ B.rank + A.rank ≤ card ι := by
  classical
  obtain ⟨C, hC⟩ := (LinearMap.range A.mulVecLin).exists_isCompl
  obtain ⟨K', hK'⟩ := (LinearMap.ker A.mulVecLin).exists_isCompl
  have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hc := Submodule.finrank_add_eq_of_isCompl hC
  have hdim : Module.finrank k (LinearMap.ker A.mulVecLin) = Module.finrank k C := by omega
  let e : LinearMap.ker A.mulVecLin ≃ₗ[k] C := LinearEquiv.ofFinrankEq _ _ hdim
  let g0 : (ι → k) →ₗ[k] C := LinearMap.ofIsCompl hK' e.toLinearMap 0
  let g : (ι → k) →ₗ[k] (ι → k) := C.subtype ∘ₗ g0
  have hg : ∀ u : LinearMap.ker A.mulVecLin, g u = (e u : ι → k) := fun u =>
    congrArg Subtype.val (LinearMap.ofIsCompl_apply_left hK' u)
  have hBl : (LinearMap.toMatrix' g).mulVecLin = g := by
    rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hBv : ∀ u, LinearMap.toMatrix' g *ᵥ u = g u := fun u => by
    rw [← Matrix.mulVecLin_apply, hBl]
  refine ⟨LinearMap.toMatrix' g, ?_, ?_⟩
  · rw [← Matrix.mulVec_injective_iff_isUnit]
    have key : ∀ u, (A + LinearMap.toMatrix' g) *ᵥ u = 0 → u = 0 := by
      intro u hu
      rw [Matrix.add_mulVec, hBv] at hu
      have h1 : A *ᵥ u ∈ LinearMap.range A.mulVecLin := ⟨u, rfl⟩
      have h2 : A *ᵥ u ∈ C := by
        rw [eq_neg_of_add_eq_zero_left hu]
        exact C.neg_mem (g0 u).2
      have h3 : A *ᵥ u = 0 := (Submodule.disjoint_def.1 hC.disjoint) _ h1 h2
      have hker : u ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.2 h3
      have h4 : g u = 0 := by rw [h3, zero_add] at hu; exact hu
      rw [hg ⟨u, hker⟩] at h4
      have h5 : e ⟨u, hker⟩ = 0 := Subtype.ext h4
      exact congrArg Subtype.val (e.map_eq_zero_iff.1 h5)
    intro v w hvw
    exact sub_eq_zero.1 (key (v - w) (by rw [Matrix.mulVec_sub, hvw, sub_self]))
  · have hB : (LinearMap.toMatrix' g).rank ≤ Module.finrank k C := by
      rw [Matrix.rank, hBl]
      exact Submodule.finrank_mono (by rintro _ ⟨v, rfl⟩; exact (g0 v).2)
    have hA : A.rank = Module.finrank k (LinearMap.range A.mulVecLin) := rfl
    rw [Module.finrank_fintype_fun_eq_card] at hc
    omega

end MumfordTateTateForms.N
