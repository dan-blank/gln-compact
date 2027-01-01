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

variable (K α) in
theorem free_ne_top : elen (ModuleCat.of Kᵐᵒᵖ (α → K)) ≠ ⊤ := Rk.ne_top (⊤ : Submodule Kᵐᵒᵖ (α → K)) ⊥

variable {γ δ : Type} [Fintype γ] [Fintype δ]

def mx : Matrix β α K →+ (sp (free_ne_top α K) ⟶ sp (free_ne_top β K)) := (spMap _ _).comp (.mk' Mx.lin fun _ _ => LinearMap.ext fun _ => Matrix.add_mulVec ..)

end

variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] [BigLength R]
  [Algebra ℚ R] {Γ : GrMod 𝒜 (Spaces R)} {W : G → Spaces R}

end FormsAsCovers.Summit.Far.Tame
