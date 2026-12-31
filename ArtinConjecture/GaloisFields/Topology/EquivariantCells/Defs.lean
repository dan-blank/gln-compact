import ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateDefs

set_option autoImplicit false

noncomputable section
namespace ArtinGalois.TSpace
open Classical ArtinGalois.TTate

section Cx
variable (C : Type) [Group C]

structure EquivariantCellComplex (Cell : Type) [MulAction C Cell] : Type where
  dim : Cell → ℕ
  face : Cell → Cell → Prop
  inc : Cell → Cell → ℤ
  face_refl : ∀ σ, face σ σ
  face_trans : ∀ a b e, face a b → face b e → face a e
  fin_faces : ∀ σ, {τ | face τ σ}.Finite
  finite_cofaces : ∀ τ, {σ | face τ σ}.Finite
  inc_face : ∀ σ τ, inc σ τ ≠ 0 → face τ σ ∧ dim σ = dim τ + 1
  dd : ∀ σ ρ, ∑ᶠ τ, inc σ τ * inc τ ρ = 0
  fin_dim : ∃ D : ℕ, ∀ σ, dim σ ≤ D
  dim_smul : ∀ (g : C) σ, dim (g • σ) = dim σ
  face_smul : ∀ (g : C) τ σ, face (g • τ) (g • σ) ↔ face τ σ
  inc_smul : ∀ (g : C) σ τ, inc (g • σ) (g • τ) = inc σ τ

variable {C} {Cell : Type} [MulAction C Cell]

variable (X : EquivariantCellComplex C Cell) (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

structure Sys : Type where
  res : Cell → Cell → M →ₗ[R] M
  res_refl : ∀ σ, res σ σ = LinearMap.id
  res_trans : ∀ a b e, X.face a b → X.face b e → res e b ∘ₗ res b a = res e a
  tr : C → Cell → M →ₗ[R] M
  tr_one : ∀ σ, tr 1 σ = LinearMap.id
  tr_mul : ∀ (g h : C) σ, tr (g * h) σ = tr g (h • σ) ∘ₗ tr h σ
  tr_res : ∀ (g : C) τ σ, X.face τ σ → tr g σ ∘ₗ res σ τ = res (g • σ) (g • τ) ∘ₗ tr g τ
  stalk : Cell → Submodule R M
  res_stalk : ∀ τ σ, X.face τ σ → ∀ m ∈ stalk τ, res σ τ m ∈ stalk σ
  tr_stalk : ∀ (g : C) σ, ∀ m ∈ stalk σ, tr g σ m ∈ stalk (g • σ)

structure EquivariantLocalSystem extends Sys X R M where
  back : Cell → Cell → M →ₗ[R] M
  back_res : ∀ τ σ, X.face τ σ → back σ τ ∘ₗ res σ τ = LinearMap.id ∧ res σ τ ∘ₗ back σ τ = LinearMap.id
  back_stalk : ∀ τ σ, X.face τ σ → ∀ m ∈ stalk σ, back σ τ m ∈ stalk τ

variable {X R M}

@[nolint unusedArguments] def Fn (_F : Sys X R M) : Type := Cell → M

instance (F : Sys X R M) : AddCommGroup (Fn F) := inferInstanceAs (AddCommGroup (Cell → M))
instance (F : Sys X R M) : Module R (Fn F) := inferInstanceAs (Module R (Cell → M))

def act (F : Sys X R M) (g : C) (f : Fn F) : Fn F := fun σ => F.tr g (g⁻¹ • σ) (f (g⁻¹ • σ))

instance (F : Sys X R M) : DistribMulAction C (Fn F) where
  smul := act F
  one_smul f := by funext σ; show F.tr 1 _ _ = _; simp [F.tr_one]
  mul_smul g h f := by
    funext σ
    show F.tr (g * h) ((g * h)⁻¹ • σ) (f ((g * h)⁻¹ • σ)) = F.tr g (g⁻¹ • σ) (F.tr h (h⁻¹ • g⁻¹ • σ) (f (h⁻¹ • g⁻¹ • σ)))
    rw [F.tr_mul, mul_inv_rev, mul_smul, LinearMap.comp_apply, smul_inv_smul]
  smul_zero g := by funext σ; show F.tr g _ 0 = 0; simp
  smul_add g f f' := by funext σ; show F.tr g _ (f _ + f' _) = F.tr g _ (f _) + F.tr g _ (f' _); simp

def bd (F : EquivariantLocalSystem X R M) (c : Fn F.toSys) : Fn F.toSys := fun τ =>
  (-1 : ℤ) ^ X.dim τ • ∑ᶠ σ, X.inc σ τ • F.back σ τ (c σ)

variable {F : Sys X R M}

abbrev EquivariantCochain (F : Sys X R M) : Type := ∀ a : ℕ, Coch C (Fn F) a

end Cx

end ArtinGalois.TSpace
