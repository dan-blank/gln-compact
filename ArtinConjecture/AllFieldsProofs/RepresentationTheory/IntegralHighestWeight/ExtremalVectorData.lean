import ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.Defs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false
noncomputable section
open TensorProduct
namespace ArtinAllFieldsLemmas.HighestWeightLatticeDatum

def Dat (O : Type) [CommRing O] {G : Type} [Group G] (Lo Up : Set G) (Cg : O → Set G) (χ : G → O) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module O V) (ρ : Representation O G V) (v : V) (ell : V →ₗ[O] O),
    Module.Free O V ∧ Module.Finite O V ∧ ell v = 1 ∧ (∀ g ∈ Lo, ρ g v = χ g • v) ∧
    (∀ g ∈ Up, ell ∘ₗ ρ g = χ g • ell) ∧ ∀ q, ∀ g ∈ Cg q, ∀ x, ∃ y, ρ g x - x = q • y

section
variable {O : Type} [CommRing O] {G : Type} [Group G] {Lo Up : Set G} {Cg : O → Set G}

theorem Dat.char (φ : G →* O) (h : ∀ q, ∀ g ∈ Cg q, q ∣ φ g - 1) : Dat O Lo Up Cg φ := by
  let ρ : Representation O G O :=
    { toFun := fun g => φ g • LinearMap.id
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_comm] }
  refine ⟨O, inferInstance, inferInstance, ρ, 1, LinearMap.id, inferInstance, inferInstance, rfl,
    fun g _ => rfl, fun g _ => LinearMap.ext fun x => rfl, fun q g hg x => ?_⟩
  obtain ⟨c, hc⟩ := h q g hg
  refine ⟨c * x, ?_⟩
  show φ g * x - x = q * (c * x)
  linear_combination x * hc

theorem Dat.mul {χ χ' : G → O} (h : Dat O Lo Up Cg χ) (h' : Dat O Lo Up Cg χ') :
    Dat O Lo Up Cg (fun g => χ g * χ' g) := by
  obtain ⟨V, i1, i2, ρ, v, l, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨W, j1, j2, σ, w, m, k1, k2, k3, k4, k5, k6⟩ := h'
  refine ⟨V ⊗[O] W, inferInstance, inferInstance, ρ.tprod σ, v ⊗ₜ w, LinearMap.mul' O O ∘ₗ TensorProduct.map l m,
    inferInstance, inferInstance, ?_, fun g hg => ?_, fun g hg => ?_, fun q g hg x => ?_⟩
  · simp [h3, k3]
  · simp [Representation.tprod_apply, h4 g hg, k4 g hg, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, mul_comm]
  · refine TensorProduct.ext' fun x y => ?_
    have e1 : l (ρ g x) = χ g * l x := LinearMap.congr_fun (h5 g hg) x
    have e2 : m (σ g y) = χ' g * m y := LinearMap.congr_fun (k5 g hg) y
    simp [Representation.tprod_apply, e1, e2]
    ring
  · induction x with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      obtain ⟨y, hy⟩ := h6 q g hg a
      obtain ⟨z, hz⟩ := k6 q g hg b
      refine ⟨y ⊗ₜ σ g b + a ⊗ₜ z, ?_⟩
      rw [Representation.tprod_apply, TensorProduct.map_tmul, smul_add, TensorProduct.smul_tmul', ← TensorProduct.tmul_smul,
        ← hy, ← hz, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel
    | add a b ha hb =>
      obtain ⟨y, hy⟩ := ha
      obtain ⟨z, hz⟩ := hb
      exact ⟨y + z, by rw [map_add, smul_add, ← hy, ← hz]; abel⟩

theorem Dat.one : Dat O Lo Up Cg (fun _ => 1) := Dat.char (1 : G →* O) (fun q g _ => ⟨0, by simp⟩)

end

variable (O : Type) [CommRing O] (N : ℕ)

variable {O N}

end ArtinAllFieldsLemmas.HighestWeightLatticeDatum
