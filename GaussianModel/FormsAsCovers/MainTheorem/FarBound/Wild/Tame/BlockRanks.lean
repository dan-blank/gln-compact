import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Flanders.CompleteSpaces
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.RegularityBound
import GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.GaugedSpaces

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Tame

open CategoryTheory Limits RamanujanBound GenericFibreTheory.Rational Finset

attribute [local instance] Abelian.hasFiniteBiproducts

variable {α β : Type} [Fintype α] [Fintype β] {x η : ℝ}

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {T U V W : C} (f : α → β → (U ⟶ V))

def blockMatrixRank : ℝ := rank (biproduct.matrix f)

variable {f}

end

section
open GaussianFoundations.Laurent QuaternionForms
variable {K U V W : Type} [OpField K] [AddCommGroup U] [Module Kᵐᵒᵖ U] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W]

abbrev sp (u : elen (ModuleCat.of Kᵐᵒᵖ U) ≠ ⊤) : Spaces Kᵐᵒᵖ := ⟨(toQuot _).obj (.of _ U), serreQuotientLength_obj.trans_ne u⟩

variable (u : elen (ModuleCat.of Kᵐᵒᵖ U) ≠ ⊤) (v : elen (ModuleCat.of Kᵐᵒᵖ V) ≠ ⊤) (w : elen (ModuleCat.of Kᵐᵒᵖ W) ≠ ⊤)

def spMap : (U →ₗ[Kᵐᵒᵖ] V) →+ (sp u ⟶ sp v) := .mk' (fun f => ObjectProperty.homMk ((toQuot _).map (ModuleCat.ofHom f))) fun _ _ => ObjectProperty.hom_ext _ (toQuot _).map_add

theorem spMap_comp (f g) : spMap u v f ≫ spMap v w g = spMap u w (g ∘ₗ f) := ObjectProperty.hom_ext _ ((toQuot _).map_comp ..).symm

theorem rank_spMap (f) : RamanujanBound.rank (spMap u v f) = (Rk f.range ⊥).toReal := Language.Thick.rank_eq_erank _ _ (.refl _) |>.trans (congrArg _ (Robustness.Sub.erank_eq _))

variable (K α) in
theorem free_ne_top : elen (ModuleCat.of Kᵐᵒᵖ (α → K)) ≠ ⊤ := Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ (α → K)) ⊥

variable {γ δ : Type} [Fintype γ] [Fintype δ]

def mx : Matrix β α K →+ (sp (free_ne_top α K) ⟶ sp (free_ne_top β K)) := (spMap _ _).comp (.mk' Mx.lin fun _ _ => LinearMap.ext fun _ => Matrix.add_mulVec ..)

theorem matrixHom_comp (A : Matrix β α K) (B : Matrix γ β K) : mx A ≫ mx B = mx (B * A) := (spMap_comp ..).trans (congrArg _ (LinearMap.ext fun _ => Matrix.mulVec_mulVec ..))

theorem rank_matrixHom (A : Matrix β α K) : RamanujanBound.rank (mx A) = Mx.rk A := rank_spMap ..

theorem blockMatrixRank_eq_rk (A : α → β → Matrix δ γ K) : blockMatrixRank (mx <| A · ·) = Mx.rk (.of fun (j : β × δ) (i : α × γ) => A i.1 j.1 j.2 i.2) := by
  classical
  let p {α γ : Type} (i : α) : Matrix γ (α × γ) K := .of fun k x => if x = (i, k) then 1 else 0
  have inv (α γ : Type) [Fintype α] [Fintype γ] : biproduct.desc (fun i : α => mx (p (γ := γ) i).transpose) ≫ biproduct.lift (mx <| p ·) = 𝟙 _ := by
    refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
    simp only [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, matrixHom_comp, Category.id_comp]
    obtain rfl | n := eq_or_ne i j
    · rw [biproduct.ι_π_self, show p (γ := γ) i * (p (γ := γ) i).transpose = 1 by ext; simp [p, Matrix.mul_apply, Matrix.one_apply, eq_comm]]
      exact ObjectProperty.hom_ext _ ((congrArg _ (ModuleCat.hom_ext (LinearMap.ext Matrix.one_mulVec))).trans ((toQuot _).map_id _))
    · rw [biproduct.ι_π_ne _ n, show p (γ := γ) j * (p (γ := γ) i).transpose = 0 by ext; simp [p, Matrix.mul_apply, n], map_zero]
  have := epi_of_epi_fac (inv α γ); have := mono_of_mono_fac (inv β δ)
  rw [blockMatrixRank, ← rank_comp_mono _ (biproduct.desc fun j : β => mx (p (γ := δ) j).transpose), ← rank_epi_comp (biproduct.lift fun i : α => mx (p (γ := γ) i)), ← rank_matrixHom]
  simp only [biproduct.matrix_desc, biproduct.lift_desc, matrixHom_comp, ← map_sum]
  congr 2; ext ⟨_, _⟩ ⟨_, _⟩; simp [p, Matrix.sum_apply, Matrix.mul_apply, ite_and]

end

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
  [Algebra ℚ R] {Γ : GrMod 𝒜 (Spaces R)} {W : G → Spaces R}

end FormsAsCovers.Summit.Far.Tame
