import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem morphism_neg {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {C : Cv K Ω}
    {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) : Mor k C T (-π) := by
  intro V y hy
  have h0 : π V = ZarhinThetaJacobians.cl T (Quotient.out (π V)) := (Quotient.out_eq' (π V)).symm
  set y₀ := Quotient.out (π V) with hy₀
  have hl : y + y₀ ∈ T.Λ := by
    have : ZarhinThetaJacobians.cl T y = ZarhinThetaJacobians.cl T (-y₀) := by
      rw [← hy]
      show -π V = _
      rw [h0]
      rfl
    have := QuotientAddGroup.eq_iff_sub_mem.1 this
    rwa [sub_neg_eq_add] at this
  obtain ⟨hfl, hσ, hred⟩ := hπ V y₀ h0
  refine ⟨?_, ?_, ?_⟩
  · have e : y = -y₀ + (y + y₀) := by abel
    calc T.fl y = T.fl (-y₀ + (y + y₀)) := by rw [← e]
      _ ≤ T.fl (-y₀) ⊔ T.fl (y + y₀) := PointFieldGenericSum.pointField_add_le hT _ _
      _ ≤ C.ptF (k0 K k Ω) V := sup_le ((PointFieldGenericSum.pointField_neg_le₂ hT y₀).trans hfl)
          (by rw [hT.o5c _ hl]; exact bot_le)
  · intro σ hσk
    show -π (C.gp σ V) = _
    rw [hσ σ hσk]
    show ZarhinThetaJacobians.cl T (-(σ • y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hσl := (hT.o4 σ).1 _ hl
    have : -(σ • y₀) - σ • y = -(σ • (y + y₀)) := by rw [smul_add]; abel
    rw [this]
    exact T.Λ.neg_mem hσl
  · intro s u rd rp hs hRj
    show -π (rp V) = _
    rw [hred s u rd rp hs hRj]
    show ZarhinThetaJacobians.cl T (-(T.red s y₀)) = _
    apply QuotientAddGroup.eq_iff_sub_mem.2
    have hrl := (hT.o8 s hs).1 _ hl
    have : -(T.red s y₀) - T.red s y = -(T.red s (y + y₀)) := by rw [map_add]; abel
    rw [this]
    exact T.Λ.neg_mem hrl

end PadicSections.G.Mv
