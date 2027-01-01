import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GraphAction
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Skoda

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Far.Lift.Bridge
open CategoryTheory Limits RamanujanBound RamanujanBound.Slicing RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes ModuleCat.Algebra

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {A : Rich 𝔸} {β : Bridge A} {F Y : 𝔸.Mod R} {T : 𝔸.Mod R → ℝ} {w e γ : ℝ}
  {V V' : Big.{1}} {Θ : (β.far.cls R).prop.FullSubcategory ⥤ V.V} {X X' : Ops (Sym A) (Spaces R)}

variable {b b' : β.ApproximatingLocalClass T w} {U W : Spaces R} {p : U ⟶ X.obj} {p' : U ⟶ X'.obj}

namespace ApproximatingLocalClass.End
variable (E : b.End e X)

instance (n) : IsIso (β.cross b.D.h n E.F.1) := isIso_cross E.F.2.inv b.eq n

variable (h : IsHeart T w Θ) {O : (β.far.cls R).prop.FullSubcategory} (f : O ⟶ b.toFar.obj E.F) {v : U ⟶ (β.far.rule R).A.obj O.1}
  (fac : v ≫ (β.far.rule R).A.map f.hom = p ≫ E.fst)
include h fac

end ApproximatingLocalClass.End

end FormsAsCovers.Summit.Far.Lift.Bridge
