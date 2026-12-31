import GaussianModel.Ramanujan.Variety.Koszul.LeftResolution
import GaussianModel.Ramanujan.Variety.Koszul.Depth
import GaussianModel.Ramanujan.Variety.Koszul.LocalCohomologyShift
import GaussianModel.Ramanujan.Variety.Smooth.VectorBundle

namespace RamanujanBound.Variety.Mod
open Finset CategoryTheory Function Filter TensorProduct

variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {g h : X.G}

theorem exists_tensor_free {n : ℕ} (M : X.Mod) (d : Fin n → X.G) : ∃ f : (pi fun i => M.twist (d i)) ⟶ M.tensor (X.free d), Bijective f.hom := by
  let e := (finsuppScalarRight X.A X.A M (Fin n) ≪≫ₗ Finsupp.linearEquivFunOnFinite ..).symm
  refine ⟨⟨e, fun {g m} hm => ?_⟩, e.bijective⟩
  have : e m = ∑ i, m i ⊗ₜ Finsupp.single i 1 := (LinearEquiv.symm_apply_eq _).2 (by ext; simp [Finsupp.single_apply])
  refine (congrArg (· ∈ _) this).mpr (sum_mem fun i _ => M.tmul_mem (X.free d) (h := -d i) (mem_pi.1 hm i) ((Submodule.mem_iInf _).2 fun j => ?_) (by simp))
  obtain rfl | n := eq_or_ne i j <;> simp [X.one_mem, *]

variable [IsNoetherianRing X.A]

theorem exists_good_tensor (V : X.Mod) [Module.Finite X.A V] : ∃ B : Finset X.G, ∀ M : X.Mod,
    (∀ x : X.Point, Module.Flat x.Ring (x.Stalk M) ∨ Module.Flat x.Ring (x.Stalk V)) →
    ∀ g, (∀ b ∈ B, M.Good (g + b)) → (M.tensor V).Good g := by
  obtain ⟨j, hj⟩ := exists_goodFrom X
  refine (Nat.decreasingInduction (motive := fun j _ => ∀ (V : X.Mod) [Module.Finite X.A V], ∃ B : Finset X.G, ∀ M : X.Mod,
    (∀ x, X.FlatOn {x} M ∨ X.FlatOn {x} V) → ∀ g, (∀ b ∈ B, M.Good (g + b)) → (M.tensor V).GoodFrom j g) (fun j _ ih V _ => ?_)
    (fun _ _ => ⟨∅, fun _ _ _ _ => hj ..⟩) j.zero_le V).imp fun _ H M flat g good => (H M (by simpa [FlatOn]) g good).good
  obtain ⟨n, d, v, hv, top⟩ := V.exists_generators (S := ⊤) Module.Finite.fg_top
  let p : X.free (fun i => -d i) ⟶ V :=
    ⟨Finsupp.linearCombination X.A v, fun h => sum_mem fun i _ => V.smul_mem' ((Submodule.mem_iInf _).1 h i) (hv i) (by simp)⟩
  have hp : Surjective p.hom := LinearMap.range_eq_top.1 ((Finsupp.range_linearCombination _).trans top)
  have ex := p.hom.exact_subtype_ker_map
  obtain ⟨B, H⟩ := ih (ker p)
  refine ⟨B ∪ univ.image (-d ·), fun M flat g good => ?_⟩
  obtain ⟨e, he⟩ := M.exists_tensor_free (-d ·)
  exact (H M (fun x => (flat x).imp_right fun h => flatOn_of_flat.ker h (.of_surjective hp)) g fun b hb => good b (by simp [hb])).coker
    (f := tensorMap (𝟙 M) (incl _ p.hom.ker)) (f' := tensorMap (𝟙 M) p) ((good_congr e he).1 (good_pi.2 fun i => good_twist.2 (good _ (by simp))))
    (fun x _ => (flat x).elim (·.injOn_lTensor (.of_injective p.hom.ker.injective_subtype) x rfl)
      (·.injOn_lTensor_of_coker (Q := M) (.of_injective p.hom.ker.injective_subtype) (.of_exact ex) (.of_surjective hp) x rfl))
    (lTensor_exact M ex hp) (LinearMap.lTensor_surjective M hp)

end RamanujanBound.Variety.Mod
