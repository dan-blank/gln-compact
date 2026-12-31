import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FieldOfDefinition.MinimalField
import AnabelianGeometry.Foundations.Curves.CartierProductFamily.RationalDivisorFixed

noncomputable section

open Classical

namespace PadicSections.G.DefinitionFieldPushforward

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem gl_push (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (σ : Ω ≃ₐ[K] Ω)
    {L : IntermediateField K Ω} {D : C.Dv} (hD : D ∈ RationallySpannedDivisors C L) : C.gs σ D ∈ RationallySpannedDivisors C (L.map σ.toAlgHom) := by
  intro N
  have hpush : C.gs σ (D + C.nInf N) = C.gs σ D + C.nInf N := by
    show B.HDiv.push (C.lift σ) (D + C.nInf N) = _
    rw [map_add]
    exact congrArg (C.gs σ D + ·) (PadicSections.G.GaloisLiftRiemannRochSpace.galoisConj_nInf hp hU hC σ N)
  unfold Cv.IsSpannedOverSubfield
  refine le_antisymm ?_ (Submodule.span_le.mpr fun x hx => hx.1)
  intro f hf
  set g := (C.lift σ).σ.symm f with hg
  have hgf : (C.lift σ).σ g = f := by rw [hg, RingEquiv.apply_symm_apply]
  have hgL : g ∈ B.LSp (D + C.nInf N) := by
    rw [DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ), hgf]
    show f ∈ B.LSp (C.gs σ (D + C.nInf N))
    rw [hpush]; exact hf
  rw [hD N] at hgL
  rw [← hgf]
  have claim : ∀ x ∈ Submodule.span Ω ((B.LSp (D + C.nInf N) : Set C.F) ∩ C.FunctionSubfieldOver L),
      (C.lift σ).σ x ∈ Submodule.span Ω ((B.LSp (C.gs σ D + C.nInf N) : Set C.F) ∩
        C.FunctionSubfieldOver (L.map σ.toAlgHom)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      refine Submodule.subset_span ⟨?_, PadicSections.G.GaloisLiftRiemannRochSpace.lift_mem_functionsOver_map hC σ L x hx.2⟩
      have := (DivisorPushAutomorphism.mem_riemannRochSpace_iff_mem_push (C.lift σ) _ x).1 hx.1
      show (C.lift σ).σ x ∈ B.LSp (C.gs σ D + C.nInf N)
      rw [← hpush]; exact this
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
    | smul c x _ h1 =>
      rw [PadicSections.G.GaloisActionBiforms.lift_semi hC σ c x]
      exact Submodule.smul_mem _ _ h1
  exact claim g hgL

end PadicSections.G.DefinitionFieldPushforward
