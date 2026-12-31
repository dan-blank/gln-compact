import GaussianModel.SteinbergRankThree.Lamination.Cells.Points
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle
import GaussianModel.SteinbergRankThree.PadicHalfSpace.GraphIdeals

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Function Set
open scoped NNReal

variable [Datum] {σ : Scale} {ψ : Gt → ℝ} {C : Set G}

@[simp] theorem cellWeight_smul (x ψ) (i : σ) (γ : Γ) (g z) : cellWeight x ψ i (γ • g) (γ • z) = cellWeight x ψ i g z :=
  (finprod_comp_equiv (MulAction.toPerm γ)).symm.trans <| finprod_congr fun y => by
    rw [MulAction.toPerm_apply, place_smul, Γ.smul_eq_unitMat, Γ.smul_eq_unitMat, gap_smul]

namespace IsSimple

theorem isStep_thickness (h : IsSimple ψ) (x z) : IsStep fun g => thickness x ψ (place g z) := .of_locally (β := Set (Gt × ℝ)) fun C c => by
  obtain ⟨R, r⟩ := exists_region z
  have f := ((finite_reps x h.compact c R).image Prod.fst).prod h.finite
  refine ⟨_, (IsStep.of_sets (Z := fun p : f.toFinset => {g | ψ (onLeaf p.1.1 g) = p.1.2}) (fun _ => (h.measurable.comp (measurable_onLeaf _)) (.singleton _))
    fun _ _ => toFinite _).map (Subtype.val '' ·), fun g a g' b e => ?_⟩
  wlog l : thickness x ψ (place g' z) < thickness x ψ (place g z) generalizing g g' with H
  · exact (not_lt.1 l).eq_or_lt.elim id fun l => (H g' b g a e.symm l).symm
  have p := (thickness_nonneg h.nonneg).trans_lt l
  obtain ⟨u, d, m⟩ := (mem_cellPoints (S := {u | _ ≤ ψ u})).1 ((h.le_thickness_iff p).1 le_rfl)
  have e : ψ (onLeaf u g') = ψ (onLeaf u g) := (Set.ext_iff.1 (Subtype.val_injective.image_injective e)
    ⟨(u, _), f.mem_toFinset.2 ⟨⟨(u, z), ⟨d, r, g, a, subset_closure (p.trans_le m).ne'⟩, rfl⟩, onLeaf u g, rfl⟩⟩).1 rfl
  exact l.le.antisymm' (le_trans m (e.ge.trans (h.le_thickness (onLeaf_smul d g'))))

theorem exists_points (h : IsSimple ψ) (x) (c : IsCompact C) (R) : ∃ F : Finset Hs, (∀ y ∈ F, ∃ g ∈ C, y ∈ cellPoints x (support ψ) g) ∧
    ∀ F' ⊇ F, ∀ i : σ, ∀ g ∈ C, ∀ z ∈ region Hs R, cellWeight x ψ i g z = ∏ y ∈ F', gap y z ^ expo (thickness x ψ (place g y)) i := by
  have f : {y ∈ region Hs (4 + R) | ∃ g ∈ C, y ∈ cellPoints x (support ψ) g}.Finite :=
    (finite_cellPoints x h.compact c _).subset fun y ⟨r, g, a, b⟩ => ⟨r, g, a, cellPoints_mono subset_closure b⟩
  refine ⟨f.toFinset, fun y m => (f.mem_toFinset.1 m).2, fun F l i g a z r => finprod_eq_prod_of_mulSupport_subset _ fun y n =>
    l (f.mem_toFinset.2 ⟨mem_region_iff_height.2 ?_, g, a, ?_⟩)⟩
  · grw [height_le_spread z, spread_comm, spread_le_of_gap ((gap_le_one y z).lt_of_ne fun e => n (by simp [e])), mem_region_iff_height.1 r, pow_add]
  · have o : thickness x ψ (place g y) ≠ 0 := fun e => n (by simp [e])
    obtain ⟨u, a, b⟩ := h.exists_thickness o
    exact ⟨u, b.trans_ne o, a⟩

theorem cellWeight_le (h : IsSimple ψ) (x) (i : σ) (g y z) : cellWeight x ψ i g z ≤ gap y z ^ expo (thickness x ψ (place g y)) i := by
  classical
  obtain ⟨R, r⟩ := exists_region z
  obtain ⟨F, -, e⟩ := h.exists_points (σ := σ) x (isCompact_singleton (x := g)) R
  rw [e _ (F.subset_insert y) i g rfl z r, ← Finset.mul_prod_erase _ _ (F.mem_insert_self y)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one fun _ _ => pow_le_one' (gap_le_one ..) _)

theorem isWeight (h : IsSimple ψ) (x) : IsWeight (cellWeight (σ := σ) x ψ) := .of_locally fun R _ c =>
  let ⟨F, _, e⟩ := h.exists_points (σ := σ) x c R
  ⟨_, .prod (s := F) fun y _ => (IsWeight.of_bounded fun _ => ⟨1, fun z _ => gap_le_one y z⟩).profile (h.isStep_thickness x y), e F le_rfl⟩

end IsSimple

end SteinbergRankThree.Lam
