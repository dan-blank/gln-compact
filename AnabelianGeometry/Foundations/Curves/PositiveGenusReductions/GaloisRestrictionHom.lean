import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups
import AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A]
  {l n : ℕ} {S : Fin n → HPlace k₁ L}

namespace GrdOne2R4HeartGalB

variable {N : IntermediateField L (twT k₁ L A l (Set.range S))}
  {K : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S))}

theorem stab (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (hσ : σ ∈ grdOneH N) (x : twT k₁ L A l (Set.range S))
    (hx : x ∈ IntermediateField.fixedField K) : σ x ∈ IntermediateField.fixedField K := by
  rw [IntermediateField.mem_fixedField_iff] at hx ⊢
  intro k hk
  have hk' : σ⁻¹ * k * σ⁻¹⁻¹ ∈ K := hn σ⁻¹ (inv_mem hσ) k hk
  rw [inv_inv] at hk'
  have := hx _ hk'
  have e : k (σ x) = σ ((σ⁻¹ * k * σ) x) := by
    simp [AlgEquiv.mul_apply]
  rw [e, this]

def res (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : grdOneH N) : IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h where
  toFun x := ⟨(σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) x, stab hn σ σ.2 x x.2⟩
  invFun x := ⟨(σ : towerGaloisGroup₂ k₁ L A l (Set.range S))⁻¹ x, stab hn _ (inv_mem σ.2) x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp
  commutes' c := by
    apply Subtype.ext
    have hc := (IntermediateField.mem_fixingSubgroup_iff _ _).1 σ.2 (c : twT k₁ L A l (Set.range S)) c.2
    exact hc

theorem res_apply (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K)
    (σ : grdOneH N) (x : IntermediateField.extendScalars h) :
    ((res h hn σ x : IntermediateField.extendScalars h) : twT k₁ L A l (Set.range S)) =
      (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) x := rfl

def resHom (h : N ≤ IntermediateField.fixedField K) (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) :
    grdOneH N →* (IntermediateField.extendScalars h ≃ₐ[N] IntermediateField.extendScalars h) where
  toFun := res h hn
  map_one' := by ext; rfl
  map_mul' σ τ := by ext; rfl


theorem isGalois (h : N ≤ IntermediateField.fixedField K)
    (hn : ∀ σ ∈ grdOneH N, ∀ k ∈ K, σ * k * σ⁻¹ ∈ K) [FiniteDimensional N (IntermediateField.extendScalars h)] :
    IsGalois N (IntermediateField.extendScalars h) := by
  haveI : IsGalois L (twT k₁ L A l (Set.range S)) := isGalois_proLTower k₁ L A l (Set.range S)
  apply IsGalois.of_fixedField_eq_bot
  rw [eq_bot_iff]
  intro x hx
  rw [IntermediateField.mem_fixedField_iff] at hx
  have hxN' : (x : twT k₁ L A l (Set.range S)) ∈
      IntermediateField.fixedField (IntermediateField.fixingSubgroup N) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have := hx (resHom h hn ⟨σ, hσ⟩) (Subgroup.mem_top _)
    exact congrArg Subtype.val this
  have hxN : (x : twT k₁ L A l (Set.range S)) ∈ N := by
    rwa [InfiniteGalois.fixedField_fixingSubgroup] at hxN'
  rw [IntermediateField.mem_bot]
  exact ⟨⟨x, hxN⟩, rfl⟩

end GrdOne2R4HeartGalB

end G
end PadicSections
