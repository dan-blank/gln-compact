import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Flow
import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.Absorption

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open scoped Nat
variable {G : HaarGroup} (B : Base G) {X Y Z M : Sys B.Ω} {ξ : B.SurfaceClass} {ε η t v w Λ : ℝ} {m : ℕ}

def near (ξ : B.SurfaceClass) : Filter (Sys B.Ω) := comap B.V.cls (𝓝 ξ) ⊓ 𝓟 {X | B.V.Finite X}

theorem near_finite (ξ) : ∀ᶠ X in B.near ξ, B.V.Finite X := mem_inf_of_right (mem_principal_self _)

theorem tendsto_near (ξ) : Tendsto B.V.cls (B.near ξ) (𝓝 ξ) := tendsto_comap.mono_left inf_le_left

theorem near_neBot (n : Nef ξ) : (B.near ξ).NeBot := by
  have : ξ ∈ closure (B.V.cls '' {X | B.V.Finite X}) := by
    refine n.induction isClosed_closure fun X x t t0 => subset_closure ?_
    obtain ⟨m, l⟩ := exists_nat_gt t
    have p := t0.trans_lt l
    have y : ∀ a, B.V.Finite (![X ^ m, 1] a) := Fin.forall_fin_two.2 ⟨x.pow m, .one⟩
    obtain ⟨Y, h⟩ := Family.exists_mix (𝓕 := B.V.powers) (Y := fun a _ => ![X ^ m, 1] a) (p := ![t / m, 1 - t / m])
      (fun a => .of_forall fun _ => (y a).over) (Fin.forall_fin_two.2 ⟨div_nonneg t0 p.le, sub_nonneg.2 ((div_le_one p).2 l.le)⟩) (by simp)
    obtain ⟨n, h⟩ := h.exists
    exact ⟨_, .mix h y, by simp [cls_mix h y, cls_pow x, smul_smul, p.ne', cls_one]⟩
  rwa [near, ← map_neBot_iff B.V.cls, Filter.push_pull', map_principal, ← ClusterPt, ← mem_closure_iff_clusterPt]

end SteinbergRankThree.Descent.Base
