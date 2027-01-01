import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.E3
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

theorem isClosed_subgroup_of_isClosed_inter_open {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {K V : Subgroup G}
    (hV : IsOpen (V : Set G)) (hK : IsClosed ((V : Set G) ∩ K)) : IsClosed (K : Set G) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have ho : IsOpen {y : G | x⁻¹ * y ∈ V} := hV.preimage (by fun_prop)
  obtain ⟨h, hh1, hh2⟩ := mem_closure_iff.1 hx _ ho (by simp [V.one_mem])
  have hc : h⁻¹ * x ∈ closure (K : Set G) := by
    rw [← Subgroup.topologicalClosure_coe]
    exact K.topologicalClosure.mul_mem (K.le_topologicalClosure (K.inv_mem hh2))
      (show x ∈ (K.topologicalClosure : Set G) by rwa [Subgroup.topologicalClosure_coe])
  have hv : h⁻¹ * x ∈ V := by
    have := V.inv_mem (show x⁻¹ * h ∈ V from hh1)
    simpa [mul_inv_rev] using this
  have k := hV.inter_closure ⟨hv, hc⟩
  rw [hK.closure_eq] at k
  simpa using K.mul_mem hh2 k.2

end
end AbsoluteGrothendieck.W82.En
