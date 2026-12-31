import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLTower.GoodLevel

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

open Classical

section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def psU (ψ : H ≃ₜ* H) (U : Subgroup H) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) : U ≃ₜ U where
  toFun g := ⟨ψ g, (hU g).1 g.2⟩
  invFun g := ⟨ψ.symm g, (hU (ψ.symm g)).2 ((congrArg (· ∈ U) (ψ.apply_symm_apply (g : H))).mpr g.2)⟩
  left_inv g := Subtype.ext (ψ.symm_apply_apply (g : H))
  right_inv g := Subtype.ext (ψ.apply_symm_apply (g : H))
  continuous_toFun := ((map_continuous ψ).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((map_continuous ψ.symm).comp continuous_subtype_val).subtype_mk _
end

section
variable (l : ℕ) [Fact l.Prime] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def RightInvariantContinuousFunctions (Φ U : Subgroup H) : Subalgebra ℤ_[l] C(U, ℤ_[l]) where
  carrier := {f | ∀ g a : U, (a : H) ∈ Φ → f (g * a) = f g}
  mul_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at *
    intro g a ha
    simp [hf g a ha, hf' g a ha]
  add_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at *
    intro g a ha
    simp [hf g a ha, hf' g a ha]
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq]
    intro g a ha
    simp
def ps (ψ : H ≃ₜ* H) (Φ U : Subgroup H) (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) : RightInvariantContinuousFunctions l Φ U ≃ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U where
  toFun f := ⟨(f : C(U, ℤ_[l])).comp (psU ψ U hU : C(U, U)), fun g a ha => by
    have e : (psU ψ U hU) (g * a) = (psU ψ U hU) g * (psU ψ U hU) a := Subtype.ext (map_mul ψ (g : H) (a : H))
    show (f : C(U, ℤ_[l])) ((psU ψ U hU) (g * a)) = (f : C(U, ℤ_[l])) ((psU ψ U hU) g)
    rw [e]
    exact f.2 _ _ ((hΦ a).1 ha)⟩
  invFun f := ⟨(f : C(U, ℤ_[l])).comp ((psU ψ U hU).symm : C(U, U)), fun g a ha => by
    have e : (psU ψ U hU).symm (g * a) = (psU ψ U hU).symm g * (psU ψ U hU).symm a := Subtype.ext (map_mul ψ.symm (g : H) (a : H))
    show (f : C(U, ℤ_[l])) ((psU ψ U hU).symm (g * a)) = (f : C(U, ℤ_[l])) ((psU ψ U hU).symm g)
    rw [e]
    exact f.2 _ _ ((hΦ (ψ.symm a)).2 (by simpa using ha))⟩
  map_add' f f' := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  map_smul' c f := Subtype.ext (ContinuousMap.ext fun _ => rfl)
  left_inv f := Subtype.ext (ContinuousMap.ext fun g => by
    show (f : C(U, ℤ_[l])) ((psU ψ U hU) ((psU ψ U hU).symm g)) = (f : C(U, ℤ_[l])) g
    rw [Homeomorph.apply_symm_apply])
  right_inv f := Subtype.ext (ContinuousMap.ext fun g => by
    show (f : C(U, ℤ_[l])) ((psU ψ U hU).symm ((psU ψ U hU) g)) = (f : C(U, ℤ_[l])) g
    rw [Homeomorph.symm_apply_apply])
def tau (ψ : H ≃ₜ* H) (Φ U : Subgroup H) (hΦ : (∀ g : H, g ∈ Φ ↔ (⇑ψ)^[1] g ∈ Φ)) (hU : (∀ g : H, g ∈ U ↔ (⇑ψ)^[1] g ∈ U)) (P : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U) : RightInvariantContinuousFunctions l Φ U →ₗ[ℤ_[l]] RightInvariantContinuousFunctions l Φ U :=
  (ps l ψ Φ U hΦ hU).toLinearMap ∘ₗ P ∘ₗ (ps l ψ Φ U hΦ hU).symm.toLinearMap
end
end ProLTower
end G
end PadicSections
