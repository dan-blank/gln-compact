import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ClassStabiliser
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
theorem exists_openSubgroup_mem_cyclic_conj {F G : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace F] [T2Space F]
    (κ : G →* MulAut F) (hκ : ∀ e, Continuous (κ e)) (c : F) (hκ' : Continuous fun e => κ e c) (hc : MaxCyc c) (S : Finset F) (hS : ∀ γ, ∃ z ∈ S, ConjCyc z (κ γ c)) :
    ∃ U : OpenSubgroup G, ∀ e ∈ U, ∃ q, κ e c ∈ Cyc (q * c * q⁻¹) := by
  choose z hz hz' using hS
  have hi : ∀ e, e ∈ conjCycStabilizer κ hκ c ↔ ∃ q, κ e c ∈ Cyc (q * c * q⁻¹) := fun e => ⟨fun ⟨t, ht⟩ => ⟨t, ht ▸ self_mem_cyc₇ _⟩,
    fun ⟨t, ht⟩ => ⟨t, le_antisymm (cyc_le_cyc_of_mem₄ ht) ((maxCyc_map_mulEquiv (κ e) (hκ e) (by simpa using hκ e⁻¹) hc).2 _ (cyc_le_cyc_of_mem₄ ht))⟩⟩
  have hcl : IsClosed (conjCycStabilizer κ hκ c : Set G) := by
    have k : IsCompact ((fun w : F × F => w.1 * w.2 * w.1⁻¹) '' (Set.univ ×ˢ (Cyc c : Set F))) :=
      (isCompact_univ.prod (isClosed_cyc c).isCompact).image (by fun_prop)
    convert k.isClosed.preimage hκ' using 1
    ext e
    rw [SetLike.mem_coe, hi]
    refine ⟨fun ⟨q, hq⟩ => ⟨(q, q⁻¹ * κ e c * q), ⟨trivial, by simpa [mul_assoc] using map_mem_cyc_map₄ (MulAut.conj q⁻¹) (continuous_mulAut_conj₅ _) hq⟩, by simp [mul_assoc]⟩, ?_⟩
    rintro ⟨⟨q, y⟩, ⟨-, hy⟩, he : q * y * q⁻¹ = κ e c⟩
    exact ⟨q, he ▸ map_mem_cyc_map₄ (MulAut.conj q) (continuous_mulAut_conj₅ _) hy⟩
  have hf : Finite (G ⧸ conjCycStabilizer κ hκ c) := by
    refine Finite.of_injective (fun w => (⟨z w.out, hz _⟩ : S)) fun a b hab => ?_
    have e : z a.out = z b.out := congrArg Subtype.val hab
    have k := conjCyc_map_mulEquiv (κ a.out⁻¹) (hκ _) (conjCyc_of_conjCyc_of_conjCyc (hz' a.out) (e ▸ hz' b.out))
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, ← MulAut.mul_apply, ← map_mul] at k
    rw [← a.out_eq, ← b.out_eq]
    exact QuotientGroup.eq.2 k
  have := Subgroup.finiteIndex_of_finite_quotient (H := conjCycStabilizer κ hκ c)
  exact ⟨⟨conjCycStabilizer κ hκ c, Subgroup.isOpen_of_isClosed_of_finiteIndex _ hcl⟩, fun e he => (hi e).1 he⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
