import Mathlib
import ForMathlib.Compatibility.MemLp

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace LatticeLemmas
open scoped Classical
open Polynomial Filter Topology

namespace LatticeOfBounded

variable {l : ℕ} [Fact l.Prime]

theorem mem_adjoin_algebraic (x : PadicAlgCl l) :
    ∃ y : PadicAlgCl l, IsAlgebraic ℚ y ∧ x ∈ IntermediateField.adjoin ℚ_[l] ({y} : Set (PadicAlgCl l)) := by
  have hx : IsIntegral ℚ_[l] x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have hfm := minpoly.monic hx
  have hd : (minpoly ℚ_[l] x).natDegree ≠ 0 := (minpoly.natDegree_pos hx).ne'
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x' : PadicAlgCl l, IsConjRoot ℚ_[l] x x' → x ≠ x' →
      δ ≤ ‖x - x'‖ := by
    let s := (((minpoly ℚ_[l] x).aroots (PadicAlgCl l)).toFinset.erase x).image fun x' => ‖x - x'‖
    refine ⟨(insert 1 s).min' (Finset.insert_nonempty _ _), ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro r hr
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact one_pos
      · obtain ⟨x', h', rfl⟩ := Finset.mem_image.1 hr
        exact norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_erase.1 h').1.symm)
    · intro x' hc hne
      refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨x', ?_, rfl⟩))
      exact Finset.mem_erase.2 ⟨hne.symm, Multiset.mem_toFinset.2
        ((isConjRoot_iff_mem_minpoly_aroots hx).1 hc)⟩
  set d := (minpoly ℚ_[l] x).natDegree
  set r : ℝ := δ / max ‖x‖ 1 with hr
  have hm : (0 : ℝ) < max ‖x‖ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hr0 : 0 < r := div_pos hδ hm
  have hε : 0 < r ^ d / ((d : ℝ) + 1) := by positivity
  have hQ : DenseRange (algebraMap ℚ ℚ_[l]) := by
    convert Padic.denseRange_ratCast l using 1
    exact funext fun q => eq_ratCast _ q
  obtain ⟨g, hgm, hgd, hg⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hQ hfm hε
  obtain ⟨b, hb, hxb⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (L := PadicAlgCl l) hε
    (minpoly.aeval ℚ_[l] x) hfm (hgm.map (algebraMap ℚ ℚ_[l])) (by simpa using hgd.symm) hg
    (IsAlgClosed.splits _)
  refine ⟨b, ⟨g, hgm.ne_zero, ?_⟩, ?_⟩
  · have := (mem_aroots.1 hb).2
    rwa [aeval_map_algebraMap] at this
  · refine IsKrasner.krasner (minpoly.irreducible hx).separable (IsAlgClosed.splits _)
      (Algebra.IsAlgebraic.isAlgebraic b).isIntegral fun x' hc hne => ?_
    refine lt_of_lt_of_le (hxb.trans_le (le_of_eq ?_)) (hsep x' hc hne)
    rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast hr0.le hd, hr,
      div_mul_cancel₀ _ hm.ne']


theorem exists_finite_field {N : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (τ : G →* GL (Fin N) (PadicAlgCl l))
    (hτ : Continuous fun σ => (τ σ).val) :
    ∃ E : IntermediateField ℚ_[l] (PadicAlgCl l), FiniteDimensional ℚ_[l] E ∧
      ∀ σ a b, (τ σ).val a b ∈ E := by
  let A : Set (PadicAlgCl l) := {y | IsAlgebraic ℚ y}
  have hA : A.Countable := Algebraic.countable ℚ (PadicAlgCl l)
  have : Countable A := hA.to_subtype
  let K : Finset A → IntermediateField ℚ_[l] (PadicAlgCl l) := fun S =>
    IntermediateField.adjoin ℚ_[l] (Subtype.val '' (S : Set A))
  have hfin : ∀ s : Set (PadicAlgCl l), s.Finite →
      FiniteDimensional ℚ_[l] (IntermediateField.adjoin ℚ_[l] s) := fun s hs => by
    have := hs.to_subtype
    exact IntermediateField.finiteDimensional_adjoin
      fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let H : Finset A → Set G := fun S => {σ | ∀ a b, (τ σ).val a b ∈ K S}
  have hcl : ∀ S, IsClosed (H S) := fun S => by
    have : FiniteDimensional ℚ_[l] (K S).toSubalgebra.toSubmodule := hfin _ (S.finite_toSet.image _)
    have hE := Submodule.closed_of_finiteDimensional (K S).toSubalgebra.toSubmodule
    simp only [H, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b =>
      hE.preimage ((continuous_apply b).comp ((continuous_apply a).comp hτ))
  have hU : (⋃ S, H S) = Set.univ := by
    refine Set.eq_univ_of_forall fun σ => Set.mem_iUnion.2 ?_
    choose y hy hxy using fun q : Fin N × Fin N => mem_adjoin_algebraic ((τ σ).val q.1 q.2)
    refine ⟨Finset.univ.image fun q => (⟨y q, hy q⟩ : A), fun a b => ?_⟩
    refine IntermediateField.adjoin.mono _ _ _ ?_ (hxy (a, b))
    simp
  obtain ⟨S, hS⟩ := nonempty_interior_of_iUnion_of_closed hcl hU
  obtain ⟨u, hu⟩ := hS
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun g : G => (g * ·) '' interior (H S))
    (fun g => isOpenMap_mul_left g _ isOpen_interior)
    (fun σ _ => Set.mem_iUnion.2 ⟨σ * u⁻¹, u, hu, inv_mul_cancel_right σ u⟩)
  let X : Set (PadicAlgCl l) := Subtype.val '' (S : Set A) ∪
    ⋃ g ∈ t, Set.range fun q : Fin N × Fin N => (τ g).val q.1 q.2
  refine ⟨IntermediateField.adjoin ℚ_[l] X, hfin X ((S.finite_toSet.image _).union
    (t.finite_toSet.biUnion fun g _ => Set.finite_range _)), fun σ a b => ?_⟩
  obtain ⟨g, hg, v, hv, rfl⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ σ))
  rw [map_mul, Units.val_mul, Matrix.mul_apply]
  refine sum_mem fun c _ => mul_mem (IntermediateField.subset_adjoin _ _ (Or.inr ?_))
    (IntermediateField.adjoin.mono _ _ _ Set.subset_union_left (interior_subset hv c b))
  exact Set.mem_iUnion₂.2 ⟨g, hg, (a, c), rfl⟩

end LatticeOfBounded

end LatticeLemmas
