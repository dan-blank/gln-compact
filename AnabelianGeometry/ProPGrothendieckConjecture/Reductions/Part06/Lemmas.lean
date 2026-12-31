import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.TraceFormGram
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.WeightZeroKernel.FieldAction
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CyclotomicCharacter.InfiniteImage
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.AffineModels.ValuationRings
import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CentralisingLifts
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.EdgeGroupDefs

noncomputable section
namespace ProPGrothendieck.GrothendieckReductions.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Topology Submodule
theorem mem_span_eigenvectors_inter {C V I N : Type} [Field C] [AddCommGroup V] [Module C V] (F : Filter I) (σ : I → C →+* C) (T : ∀ a, V →ₛₗ[σ a] V) (χ : I → N → C) (χ0 : ∀ a m, χ a m ≠ 0) (W : Submodule C V) (st : ∀ a, ∀ w ∈ W, T a w ∈ W)
    {f} (m : f ∈ W) (h : f ∈ span C {s | ∃ m, ∀ᶠ a in F, s = χ a m • T a s}) : f ∈ span C {s ∈ W | ∃ m, ∀ᶠ a in F, s = χ a m • T a s} := by
  classical
  replace h := mem_span_finite_of_mem_span h
  obtain ⟨t, k, h⟩ := h
  induction t using Finset.induction_on generalizing f with
  | empty => exact (show f = 0 by simpa using h) ▸ zero_mem _
  | insert b t _ ih =>
    rw [Finset.coe_insert] at h k
    obtain ⟨⟨n, hb⟩, k⟩ := Set.insert_subset_iff.1 k
    obtain ⟨r, g, o, rfl⟩ := mem_span_insert.1 h
    rcases eq_or_ne r 0 with rfl | r0
    · exact ih m k (by simpa using o)
    obtain ⟨u, -, ⟨ut, w, w1, w2⟩, mn⟩ := exists_minimal_le_of_wellFoundedLT (fun u : Finset V => u ⊆ t ∧ ∃ w ∈ W, w - b ∈ span C (u : Set V)) t ⟨le_rfl, _, smul_mem _ r⁻¹ m, by simpa [r0] using smul_mem _ r⁻¹ o⟩
    rw [← add_sub_cancel (r • w) (r • b + g)]
    refine add_mem (smul_mem _ _ (subset_span ⟨w1, n, ?_⟩)) (ih (sub_mem m (smul_mem _ _ w1)) k (by convert sub_mem o (smul_mem _ r (span_mono ut w2)) using 1; rw [smul_sub]; abel))
    filter_upwards [hb, u.eventually_all.2 fun s o => (k (ut o)).elim fun m e => e.mono fun a e => (⟨m, e⟩ : ∃ m, s = χ a m • T a s)] with a a1 a2
    have : w - χ a n • T a w ∈ span C (u : Set V) := by
      convert sub_mem w2 (smul_mem _ (χ a n) ((span_le (p := (span C (u : Set V)).comap (T a))).2 (fun s o => (a2 s o).elim fun m e => show T a s ∈ span C (u : Set V) from (smul_mem_iff _ (χ0 a m)).1 (show χ a m • T a s ∈ span C (u : Set V) by rw [← e]; exact subset_span o)) w2)) using 1
      rw [map_sub, smul_sub, ← a1]; abel
    obtain ⟨x, -, e⟩ := mem_span_finset.1 this
    obtain ⟨y, -, e'⟩ := mem_span_finset.1 w2
    refine sub_eq_zero.1 (e ▸ Finset.sum_eq_zero fun c o => by_contra fun q => ?_)
    have x0 := left_ne_zero_of_smul q
    refine Finset.notMem_erase c u (mn (y := u.erase c) ⟨(u.erase_subset c).trans ut, w - (y c / x c) • _, sub_mem w1 (smul_mem _ _ (sub_mem w1 (smul_mem _ (χ a n) (st a w w1)))), ?_⟩ (u.erase_subset c) o)
    rw [sub_right_comm, ← e, ← e', Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ o, smul_smul, div_mul_cancel₀ _ x0, sub_self, zero_add]
    exact sum_mem fun s o => sub_mem (smul_mem _ _ (subset_span o)) (smul_mem _ _ (smul_mem _ _ (subset_span o)))
end ProPGrothendieck.GrothendieckReductions.T
