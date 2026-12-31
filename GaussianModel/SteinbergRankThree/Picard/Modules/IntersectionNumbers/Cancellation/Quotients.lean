import GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {h : ℕ} {t : ℕ → Fin h → Ω.Map Unit Unit} {N Z : ℕ → Ω.Sub Unit} {R R' : Set Site} {X Y A : Ω.Sub Unit} {ι : Type*}

theorem Exact.cancel (x : Exact t (N · ⊓ Y) (Z · ⊔ A) 0) (o : ∀ a c, On R (t a c).graph) (n : ∀ a, On R (N a)) (z : ∀ a, On R (Z a))
    (y : On Rᶜ Y) (a : On Rᶜ A) (ne : ¬Y ≤ A) : Exact t N Z 0 := by
  have k : On R (koszulMap t).graph := Class.HasMap.matrix fun I J => sum_induction _ _ (fun _ _ => .add) (by simp) fun c m => by
    split; exacts [Class.HasMap.zsmul (o _ c) _, by simp]
  replace n : On R (chains h N) := Class.pi _ fun _ => n _
  replace z : On R (chains h Z) := Class.pi _ fun _ => z _
  have c : On R (chains h N ⊓ (koszulMap t).preimage (chains h Z)) := Class.inf _ n (Class.relPreimage _ k z)
  have b : On R ((koszulMap t).image (chains h N) ⊔ chains h Z) := Class.sup _ (Class.relImage _ k n) z
  have e : chains h (N · ⊓ Y) = chains h N ⊓ Y.pow _ := by ext; simp [chains, forall_and, Unique.forall_iff]
  have e' : chains h (Z · ⊔ A) = chains h Z ⊔ A.pow _ := by rw [chains, pi_sup]; congr 1; ext; simp [Unique.forall_iff]
  have l := excess_eq_zero₂.1 (x.defect_le.antisymm (exc_nonneg ..))
  rw [e, e'] at l
  have := RankTwoForms.excess_inf_sup_pow c b y a
  rw [excess_eq_zero₂.2, zero_eq_mul, excess_eq_zero₂, excess_eq_zero₂, or_iff_left ne] at this
  · refine ⟨⊥, by simp, fun f m k => ?_⟩
    obtain ⟨_, i, w, z, e⟩ := Lin.Sub.mem_sup.1 (this (x := fun p => f p.1 p.2)
      ⟨Lin.Sub.mem_pi.2 m, Lin.Map.mem_preimage.2 (Lin.Sub.mem_pi.2 fun I => (koszulMap_apply ..).symm ▸ k I)⟩)
    obtain ⟨g, m, rfl⟩ := Lin.Map.mem_image.1 i
    refine ⟨fun I i => g (I, i), 0, zero_mem _, fun I => ⟨Lin.Sub.mem_pi.1 m I, ?_⟩⟩
    convert Lin.Sub.mem_pi.1 z I using 1
    ext; simp [← koszulMap_apply, eq_sub_of_add_eq' e]
  · rw [inf_right_comm, sup_assoc]
    exact le_trans (by gcongr; exact le_sup_left) (l.trans (by gcongr; exact inf_le_left))

variable [Complete Ω]

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {ψ : Profile G}

end SteinbergRankThree.Picard.Modules
