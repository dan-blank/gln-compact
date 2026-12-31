import GaussianModel.FormsAsCovers.GenericFibre.RationalModel.Main
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Language.Model
open CategoryTheory.Limits hiding span
open CategoryTheory RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.GenericFibreTheory ZeroObject
open FormsAsCovers.Shear.Good (Short)

variable {C : Type} [SmallCategory C] [Abelian C] [Length C] {𝓜 : Type*} [Category 𝓜] [Abelian 𝓜] [Length 𝓜] {M P Q T : 𝓜}

variable (F : 𝓜 ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F 1] {A B X Y : (lin (F.obj M)).Sub Unit}

def IsSub (X : (lin (F.obj M)).Sub Unit) : Prop := ∃ (P : 𝓜) (f : P ⟶ M), span (F.map f) = X

variable {F}

variable [p : Fact (0 < len (F.obj M))]

variable {t : 𝓜 → ℝ} {L : ℝ} (h : IsWild t L)
include h

end FormsAsCovers.Language.Model
