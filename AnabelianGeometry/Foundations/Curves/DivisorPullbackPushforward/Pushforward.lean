import Mathlib
import AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Statement
import AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [IsAlgClosed k]

theorem pushforward_mapDomain (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E)
    (D' : B.HDiv k E) : ZarhinThetaJacobians.IsDivisorPushforward a D' (Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a) D') := by
  intro V
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro W _
  rw [Finsupp.single_apply]
  have e : (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a W = V) ↔ W.1.comap a.toRingHom = V.1 :=
    ⟨fun h' => by have := congrArg Subtype.val h'; exact this, fun h' => Subtype.ext h'⟩
  by_cases h : W.1.comap a.toRingHom = V.1
  · have h2 := e.2 h
    simp only [h, h2, if_true]
  · have h2 : ¬ PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a W = V := fun h' => h (e.1 h')
    simp only [h, h2, if_false]

theorem eq_mapDomain_of_pushforward (hF : B.IsFunField k F) (hE : B.IsFunField k E) (a : F →ₐ[k] E)
    (D' : B.HDiv k E) (D : B.HDiv k F) (h : ZarhinThetaJacobians.IsDivisorPushforward a D' D) :
    D = Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a) D' := by
  ext V
  rw [h V, pushforward_mapDomain hF hE a D' V]

end

theorem divisorPushforwardAdditive_holds : DivisorPushforwardAdditive := by
  intro k F E _ _ _ _ _ hk hF hE a
  haveI := hk
  refine ⟨fun D' => ⟨_, pushforward_mapDomain hF hE a D'⟩, fun D' D₁ D₂ h1 h2 => ?_, ?_⟩
  · rw [eq_mapDomain_of_pushforward hF hE a D' D₁ h1, eq_mapDomain_of_pushforward hF hE a D' D₂ h2]
  · intro D₁' D₂' D₁ D₂ h1 h2
    rw [eq_mapDomain_of_pushforward hF hE a _ _ h1, eq_mapDomain_of_pushforward hF hE a _ _ h2, ← Finsupp.mapDomain_add]
    exact pushforward_mapDomain hF hE a _

theorem divisorPushforwardComp_holds : DivisorPushforwardComp := by
  intro k F E G _ _ _ _ _ _ _ hk hF hE hG a b D'' D' D h1 h2
  haveI := hk
  rw [eq_mapDomain_of_pushforward hF hE a _ _ h2, eq_mapDomain_of_pushforward hE hG b _ _ h1, ← Finsupp.mapDomain_comp]
  have hc : (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a ∘ PadicSections.G.VBelowMap.placeBelowAlongEmbedding hE hG b) =
      PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hG (b.comp a) := by
    funext X
    apply Subtype.ext
    rfl
  rw [hc]
  exact pushforward_mapDomain hF hG (b.comp a) _

theorem pullbackPushforwardEquivariant_holds : PullbackPushforwardEquivariant := by
  intro k F E _ _ _ _ _ hk hF hE a s s' hs
  haveI := hk
  have hsi : ∀ x : F, s'.σ.symm (a x) = a (s.σ.symm x) := by
    intro x
    apply s'.σ.injective
    rw [RingEquiv.apply_symm_apply, hs, RingEquiv.apply_symm_apply]
  refine ⟨fun D D' h => ?_, fun D' D h => ?_⟩
  · intro W V t u hW ht hu
    obtain ⟨V₀, rfl⟩ : ∃ V₀, B.HPlace.push s V₀ = V := ⟨_, B.HPlace.push_inv s V⟩
    obtain ⟨W₀, rfl⟩ : ∃ W₀, B.HPlace.push s' W₀ = W := ⟨_, B.HPlace.push_inv s' W⟩
    rw [B.HDiv.push_apply, B.HDiv.push_apply]
    have hW₀ : W₀.1.comap a.toRingHom = V₀.1 := by
      ext x
      have h1 := congrArg (fun R : ValuationSubring F => s.σ x ∈ R) hW
      simp only [B.HPlace.push, ValuationSubring.mem_comap] at h1
      rw [ValuationSubring.mem_comap]
      simpa [hsi] using h1
    have key := (B.HPlace.push_eq_iff s' W₀ ((a t) ^ D V₀) (u ^ D' W₀)).2 (by
      simp only [map_zpow₀, hsi]
      exact h W₀ V₀ _ _ hW₀ (B.IsUnif.of_push s V₀ ht) (B.IsUnif.of_push s' W₀ hu))
    simp only [map_zpow₀] at key
    exact key
  · rw [eq_mapDomain_of_pushforward hF hE a _ _ h]
    have hc : PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a ∘ B.HPlace.push s' = B.HPlace.push s ∘ PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a := by
      funext W
      apply Subtype.ext
      ext x
      change a x ∈ (B.HPlace.push s' W).1 ↔ s.σ.symm x ∈ W.1.comap a.toRingHom
      simp only [B.HPlace.push, ValuationSubring.mem_comap]
      simp [hsi]
    change ZarhinThetaJacobians.IsDivisorPushforward a (Finsupp.mapDomain (B.HPlace.push s') D')
      (Finsupp.mapDomain (B.HPlace.push s) (Finsupp.mapDomain (PadicSections.G.VBelowMap.placeBelowAlongEmbedding hF hE a) D'))
    rw [← Finsupp.mapDomain_comp, ← hc, Finsupp.mapDomain_comp]
    exact pushforward_mapDomain hF hE a _

end PadicSections.G.Mv
