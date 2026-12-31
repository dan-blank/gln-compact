import GaussianModel.FormsAsCovers.HallTheorem.Gluing.SelfGluing
import GaussianModel.Ramanujan.LengthCategory.Ultraproduct

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Hall

open CategoryTheory Limits RamanujanBound Glue Filter Topology ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts

universe u u₁ v₁

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [SemiLength C]

theorem IsGenericMap.splits {B D : Type*} [Ring B] [Category D] [Abelian D] [Length D] {J : C ⥤ D} [PreservesFiniteLimits J] [PreservesFiniteColimits J] [Scales J 1]
    {X Y : C} {ρ : B →+* End X} {ρ' : B →+* End Y} {τ} (h : IsGenericMap ρ' ρ J J τ)
    (regular : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix κ ι B), ∃ n : Matrix ι κ B, b * n * b = b) (f : X ⟶ Y) [Epi f]
    (comm : ∀ b, act ρ b ≫ f = f ≫ act ρ' b) : ∃ s, s ≫ J.map f = 𝟙 _ ∧ ∀ b, J.map (act ρ' b) ≫ s = s ≫ J.map (act ρ b) := by
  classical
  have : len Y ≤ rank (τ ≫ J.map f) := by
    refine (h.le_rank (𝟙 _) f fun {ι κ} _ _ a b => ?_).trans (by simp)
    obtain ⟨n, e⟩ := regular b
    have k {μ ν : Type} [Fintype μ] [Fintype ν] (m : Matrix μ ν B) : (mat ρ m ≫ biproduct.map fun _ => f) = (biproduct.map fun _ => f) ≫ mat ρ' m := by
      ext; simp [mat, comm]
    have d : (biproduct.desc fun i => act ρ (a i)) ≫ f = (biproduct.map fun _ => f) ≫ biproduct.desc fun i => act ρ' (a i) := by ext; simp [comm]
    have x := rank_comp_le_right (kernel.lift (mat ρ b) (𝟙 _ - mat ρ b ≫ mat ρ n) (by simp [← mat_mul, ← Matrix.mul_assoc, e])) (solved ρ a b ≫ f)
    have y := rank_comp_le_right (kernel.ι (mat ρ' b)) ((𝟙 _ - mat ρ' b ≫ mat ρ' n) ≫ biproduct.desc fun i => act ρ' (a i))
    rw [show _ ≫ solved ρ a b ≫ f = (biproduct.map fun _ => f) ≫ (𝟙 _ - mat ρ' b ≫ mat ρ' n) ≫ biproduct.desc fun i => act ρ' (a i) by
      simp only [solved, Category.assoc, kernel.lift_ι_assoc, d, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, reassoc_of% k], rank_epi_comp] at x
    rw [show kernel.ι (mat ρ' b) ≫ _ = solved ρ' a b by simp [solved]] at y
    rw [Category.id_comp, rank_of_epi, len_cokernel]; linarith
  have e := (rank_le_src (τ ≫ J.map f)).antisymm (by rwa [len_obj J, one_mul])
  have := (isIso_iff_rank _).2 ⟨e, e⟩
  refine ⟨inv (τ ≫ J.map f) ≫ τ, by simp, fun b => ?_⟩
  rw [Category.assoc, IsIso.eq_inv_comp, Category.assoc, ← J.map_comp_assoc, ← comm, J.map_comp_assoc, ← reassoc_of% h.comm, ← Category.assoc τ,
    IsIso.hom_inv_id_assoc, h.comm]

end FormsAsCovers.Hall
