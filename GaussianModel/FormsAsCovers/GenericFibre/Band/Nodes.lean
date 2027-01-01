import GaussianModel.FormsAsCovers.GenericFibre.Band.RegularModuleImage
import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound Rational Functor
open NullSerreQuotient (Q)
open GrMod (mapCoefficientsFunctor)
open scoped NNReal

variable {G B σ : Type} [AddCommGroup G] [Ring B] [SetLike σ B] {𝒜 : G → σ} {J : Type} [Fintype J] (d : J → G) {C C' K S : Type*} [Category C] [Abelian C]
  [Category C'] [Abelian C'] [Category K] [Abelian K] [SemiLength K] {w : ℕ → ℝ≥0} {μ : ℝ}

variable [SemiLength C] [SemiLength C'] (E : K ⥤ C) [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1]

abbrev value (X : GrMod 𝒜 (Family K w)) : Modules 𝒜 d (Limit C (hyperfilter ℕ) w) := (toModules 𝒜 d _).obj (X.map (terms E _ w ⋙ Q _))

variable {E} (act : S → (E ⟶ E))

structure Over (X : GrMod 𝒜 (Family K w)) {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} (b : S → (Y ⟶ Y)) where
  e : value d E X ≅ Y
  comm (g : S) : (toModules 𝒜 d _).map (X.mapNat (whiskerRight (seqNat fun _ => act g) (Q _))) ≫ e.hom = e.hom ≫ b g

variable {d act} {X : GrMod 𝒜 (Family K w)} {Y : Modules 𝒜 d (Limit C (hyperfilter ℕ) w)} {b : S → (Y ⟶ Y)}

end FormsAsCovers.GenericFibreTheory.Bands
