import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Descent.OpenStabilisers
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.ProfiniteSections.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.InertiaSection
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspidalSection.SplitCaseHypotheses

namespace AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.CrossedProductExtension AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.ClassGroupPTorsion (GaM)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ClosedSurfaceTowers (nil)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem htg_of_hasOpenHodgeTateSection {π : E →* Γ} (h : HasOpenHodgeTateSection p π) : HasHodgeTateJetsSectionG1 p π := by
  obtain ⟨G3, H3, s, ρ3, ρ, ⟨hsc, hs, hρ⟩, ha, hG, hM⟩ := h
  obtain rfl : H3 = ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3 := Subgroup.ext fun τ => ha.2.2.1 τ
  let j : ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3 →* G3 := ((padicInertiaSubgroup p).subtype.comp (ClosedSurfaceGroups.InertiaOfOpenSubgroup p G3).subtype).codRestrict G3 fun τ => τ.2
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  refine ⟨G3, ρ, ⟨ha.1, fun σ hσ => ?_, s.comp j, hsc.comp hj, fun σ => hs (j σ), fun σ f => ?_⟩, hG, hM⟩
  · have := (π (s ⟨σ, hσ⟩)).2
    rwa [hs] at this
  · rw [← ha.2.2.2 σ (j σ) rfl]
    exact hρ _ f

end

end

end AbsoluteGrothendieck.ProfiniteSurfaceLocalTheorem.ExtensionsWithSection
