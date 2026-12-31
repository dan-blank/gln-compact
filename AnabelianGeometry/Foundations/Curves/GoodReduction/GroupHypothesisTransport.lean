import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspsFinite
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open B

namespace CyclicQuotientCountsTransferProof

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem trans (W W' : towerPlace k L A l S)
    (h : W.1.comap (algebraMap L _) = W'.1.comap (algebraMap L _)) :
    ∃ g : towerGaloisGroup₂ k L A l S, W' = ptCuspA_act g W := by
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main L (twT k L A l S) (tower_isGalois k L A l S) W.1 W'.1 (fun a => by
    have h1 : algebraMap L _ a ∈ W.1 ↔ a ∈ W.1.comap (algebraMap L _) := Iff.rfl
    have h2 : algebraMap L _ a ∈ W'.1 ↔ a ∈ W'.1.comap (algebraMap L _) := Iff.rfl
    rw [h1, h2, h])
  refine ⟨σ, Subtype.ext (SetLike.ext fun a => ?_)⟩
  rw [ptCuspA_mem_act, ← hσ (σ.symm a), AlgEquiv.apply_symm_apply]

theorem act_one (W : towerPlace k L A l S) : ptCuspA_act 1 W = W :=
  Subtype.ext (SetLike.ext fun a => by rw [ptCuspA_mem_act]; rfl)

theorem comap_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    (ptCuspA_act g W).1.comap (algebraMap L _) = W.1.comap (algebraMap L _) := by
  ext x
  show g.symm (algebraMap L _ x) ∈ W.1 ↔ algebraMap L _ x ∈ W.1
  rw [AlgEquiv.commutes]

theorem stab_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twStab (ptCuspA_act g W) = (twStab W).map (MulAut.conj g).toMonoidHom := by
  ext τ
  constructor
  · intro h
    refine ⟨g⁻¹ * τ * g, ptCuspA_stab_act_inv g τ W h, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  · rintro ⟨σ, hσ, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ptCuspA_stab_act g σ W hσ

end CyclicQuotientCountsTransferProof
end G
end PadicSections

namespace PadicSections
namespace G
namespace CyclicQuotientCountsTransferProof

theorem count {G G' M : Type} [Group G] [TopologicalSpace G] [Group G'] [TopologicalSpace G']
    [Group M] (e : G ≃ₜ* G') (F : ℕ → ℕ)
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) →
      Nat.card {f : H →* M | IsOpen (f.ker : Set H)} = F H.index) :
    ∀ H : Subgroup G', IsOpen (H : Set G') →
      Nat.card {f : H →* M | IsOpen (f.ker : Set H)} = F H.index := by
  intro H' hH'
  set H : Subgroup G := H'.comap e.toMulEquiv.toMonoidHom with hHdef
  have hHo : IsOpen (H : Set G) := hH'.preimage e.continuous
  have hidx : H.index = H'.index := Subgroup.index_comap_of_surjective _ e.toMulEquiv.surjective
  rw [← hidx, ← h H hHo]
  symm
  let ψ : H ≃* H' :=
    { toFun := fun x => ⟨e x, x.2⟩
      invFun := fun y => ⟨e.symm y, by
        show e (e.symm y.1) ∈ H'
        rw [ContinuousMulEquiv.apply_symm_apply]; exact y.2⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_mul' := fun x y => Subtype.ext (map_mul e x.1 y.1) }
  have hψ : Continuous ψ := (e.continuous.comp continuous_subtype_val).subtype_mk _
  have hψ' : Continuous ψ.symm := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  apply Nat.card_congr
  refine Equiv.subtypeEquiv
    { toFun := fun f => f.comp ψ.symm.toMonoidHom
      invFun := fun f => f.comp ψ.toMonoidHom
      left_inv := fun f => by ext x; simp
      right_inv := fun f => by ext x; simp } ?_
  intro f
  show IsOpen (f.ker : Set H) ↔ IsOpen ((f.comp ψ.symm.toMonoidHom).ker : Set H')
  have hk1 : ((f.comp ψ.symm.toMonoidHom).ker : Set H') = ψ.symm ⁻¹' (f.ker : Set H) := by
    ext y; exact Iff.rfl
  rw [hk1]
  refine ⟨fun o => o.preimage hψ', fun o => ?_⟩
  have := o.preimage hψ
  simpa [← Set.preimage_comp] using this

end CyclicQuotientCountsTransferProof
end G
end PadicSections

end
