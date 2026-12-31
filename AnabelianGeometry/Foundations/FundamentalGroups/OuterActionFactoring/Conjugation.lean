import Mathlib

namespace PadicSections
namespace G

section
variable {K M : Type} [Field K] [Field M] [Algebra K M]

def KeepsBaseField (τ : M ≃+* M) : Prop :=
  (∀ x : K, ∃ y : K, τ (algebraMap K M x) = algebraMap K M y) ∧
    ∀ x : K, ∃ y : K, τ.symm (algebraMap K M x) = algebraMap K M y

theorem KeepsBaseField.symm {τ : M ≃+* M} (h : KeepsBaseField (K := K) τ) :
    KeepsBaseField (K := K) τ.symm := ⟨h.2, fun x => by simpa using h.1 x⟩

def GaloisConjFun (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M) : M ≃ₐ[K] M :=
  AlgEquiv.ofRingEquiv (f := τ.symm.trans (g.toRingEquiv.trans τ)) (fun x => by
    obtain ⟨y, hy⟩ := h.2 x
    simp only [RingEquiv.coe_trans, Function.comp_apply, hy,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes]
    rw [← hy]; simp)

@[simp] theorem galoisConjFun_apply (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M)
    (x : M) : GaloisConjFun τ h g x = τ (g (τ.symm x)) := rfl

def GaloisConjMulEquiv (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) : (M ≃ₐ[K] M) ≃* (M ≃ₐ[K] M) where
  toFun := GaloisConjFun τ h
  invFun := GaloisConjFun τ.symm h.symm
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g g' := by ext x; simp

@[simp] theorem galoisConjMulEquiv_apply (τ : M ≃+* M) (h : KeepsBaseField (K := K) τ) (g : M ≃ₐ[K] M)
    (x : M) : GaloisConjMulEquiv τ h g x = τ (g (τ.symm x)) := rfl

end

end G
end PadicSections
