import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.JetConditionStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.EigenvectorApproximation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.ActionAndMarking
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
noncomputable section
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.PuncturedLineInertia.HodgeTateDescent
open AbsoluteGrothendieck.L0 (chi)

section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem additive_map_conj_eq₃ {V : Type} [Group V] (ψ : V → ℂ_[p]) (h : ∀ u v, ψ (u * v) = ψ u + ψ v) (f w : V) :
    ψ (f * w * f⁻¹) = ψ w := by
  have e := h (f * w * f⁻¹) f
  rw [inv_mul_cancel_right, h f w] at e
  linear_combination -e

theorem inertiaExtension_O (π : E →* Γ) (hπ : Continuous π) (ρ : InertiaOfOpenSubgroup p Γ →* MulAut π.ker) (hO : IsSectionConjOverInertia p π ρ)
    (V : Subgroup π.ker) (hVo : IsOpen (V : Set π.ker)) (H : Subgroup (padicInertiaSubgroup p))
    (hHo : IsOpen (H : Set (padicInertiaSubgroup p))) : ∃ O : Subgroup E, IsOpen (O : Set E) ∧
      ∀ e ∈ O, (π e : padicAbsGaloisGroup p) ∈ padicInertiaSubgroup p → ∃ (τ : InertiaOfOpenSubgroup p Γ) (f : π.ker), (τ : padicInertiaSubgroup p) ∈ H ∧
        ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) = π e ∧ f ∈ V ∧
        ∀ u : π.ker, MulAut.conjNormal e u = f * ρ τ u * f⁻¹ := by
  obtain ⟨s, hsc, hs, hρ⟩ := hO
  let C : Subgroup E := (padicInertiaSubgroup p).comap (Γ.subtype.comp π)
  let τ : C → InertiaOfOpenSubgroup p Γ := fun e => ⟨⟨π e, e.2⟩, (π e).2⟩
  have hτ : Continuous τ :=
    ((continuous_subtype_val.comp (hπ.comp continuous_subtype_val)).subtype_mk _).subtype_mk _
  have hk : ∀ e : C, (e : E) * (s (τ e))⁻¹ ∈ π.ker := fun e => by
    have : π (s (τ e)) = π e := Subtype.ext (hs (τ e))
    rw [MonoidHom.mem_ker, map_mul, map_inv, this, mul_inv_cancel]
  let f : C → π.ker := fun e => ⟨_, hk e⟩
  have hf : Continuous f := (continuous_subtype_val.mul (hsc.comp hτ).inv).subtype_mk _
  have hW : IsOpen {e : C | (τ e : padicInertiaSubgroup p) ∈ H ∧ f e ∈ V} :=
    (hHo.preimage (continuous_subtype_val.comp hτ)).inter (hVo.preimage hf)
  obtain ⟨U, hU, hUW⟩ := isOpen_induced_iff.mp hW
  have hτ1 : τ 1 = 1 := Subtype.ext (Subtype.ext (by simp [τ]))
  have h1 : (1 : E) ∈ U := by
    have : (1 : C) ∈ {e : C | (τ e : padicInertiaSubgroup p) ∈ H ∧ f e ∈ V} := by
      refine ⟨by rw [hτ1]; exact H.one_mem, ?_⟩
      have : f 1 = 1 := Subtype.ext (by simp [f, hτ1])
      rw [this]; exact V.one_mem
    rw [← hUW] at this; exact this
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1
  refine ⟨N.toOpenSubgroup.toSubgroup, N.toOpenSubgroup.isOpen, fun e he h => ?_⟩
  have hm : (⟨e, h⟩ : C) ∈ (Subtype.val ⁻¹' U : Set C) := hN he
  rw [hUW] at hm
  refine ⟨τ ⟨e, h⟩, f ⟨e, h⟩, hm.1, rfl, hm.2, fun u => Subtype.ext ?_⟩
  rw [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ]
  show _ = e * (s (τ ⟨e, h⟩))⁻¹ * _ * (e * (s (τ ⟨e, h⟩))⁻¹)⁻¹
  group
end

variable (p : ℕ) [Fact p.Prime]

end
end AbsoluteGrothendieck.UniformWeights.InertiaExtension₂
