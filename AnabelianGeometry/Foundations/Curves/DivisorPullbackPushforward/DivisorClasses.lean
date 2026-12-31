import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem pullbackClass_mk (hk : IsAlgClosed k) (hF : B.IsFunField k F) (hE : B.IsFunField k E)
    (hPuE : ZarhinThetaJacobians.PuE) (hU : DivisorPullbackUnique) (hA : DivisorPullbackAdditive) (hD : DivisorPullbackOfPrincipal)
    (a : F →ₐ[k] E) (D : B.HDiv k F) (D' : B.HDiv k E) (h : ZarhinThetaJacobians.IsDivisorPullback₂ a D D') :
    pu a (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' := by
  have ex : ∃ u : B.Pic k F →+ B.Pic k E, ∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      u (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' := by
    choose pb hpb using hPuE k F E hF hE a
    let pbh : B.HDiv k F →+ B.HDiv k E := AddMonoidHom.mk' pb fun D₁ D₂ =>
      hU k F E hk hF hE a _ _ _ (hpb (D₁ + D₂)) (hA k F E hk hF hE a _ _ _ _ (hpb D₁) (hpb D₂))
    have hle : B.Prin k F ≤ (B.Prin k E).comap pbh := by
      rintro D ⟨g, hg, hgD⟩
      refine ⟨a g, ?_, hD k F E hk hF hE a g D (pb D) hg hgD (hpb D)⟩
      intro h0
      exact hg (a.toRingHom.injective (by simpa using h0))
    refine ⟨QuotientAddGroup.map _ _ pbh hle, fun D D' h => ?_⟩
    rw [QuotientAddGroup.map_mk]
    change (QuotientAddGroup.mk (pb D) : B.Pic k E) = _
    rw [hU k F E hk hF hE a D (pb D) D' (hpb D) h]
  unfold pu
  rw [dif_pos ex]
  exact Classical.choose_spec ex D D' h

theorem pushforwardClass_mk (hk : IsAlgClosed k) (hF : B.IsFunField k F) (hE : B.IsFunField k E)
    (hPh : DivisorPushforwardAdditive) (hD : DivisorPushforwardPrincipal)
    (a : F →ₐ[k] E) (D' : B.HDiv k E) (D : B.HDiv k F) (h : ZarhinThetaJacobians.IsDivisorPushforward a D' D) :
    ph a (QuotientAddGroup.mk D') = QuotientAddGroup.mk D := by
  obtain ⟨hex, huq, hadd⟩ := hPh k F E hk hF hE a
  have ex : ∃ u : B.Pic k E →+ B.Pic k F, ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      u (QuotientAddGroup.mk D') = QuotientAddGroup.mk D := by
    choose pf hpf using hex
    let pfh : B.HDiv k E →+ B.HDiv k F := AddMonoidHom.mk' pf fun D₁ D₂ =>
      huq _ _ _ (hpf (D₁ + D₂)) (hadd _ _ _ _ (hpf D₁) (hpf D₂))
    have hle : B.Prin k E ≤ (B.Prin k F).comap pfh := fun D hD' =>
      hD k F E hk hF hE a D (pf D) hD' (hpf D)
    refine ⟨QuotientAddGroup.map _ _ pfh hle, fun D' D h => ?_⟩
    rw [QuotientAddGroup.map_mk]
    change (QuotientAddGroup.mk (pf D') : B.Pic k F) = _
    rw [huq D' (pf D') D (hpf D') h]
  unfold ph
  rw [dif_pos ex]
  exact Classical.choose_spec ex D' D h

end

end PadicSections.G.Mv
