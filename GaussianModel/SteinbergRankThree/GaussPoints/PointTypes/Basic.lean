import GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Defs
import GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {H : Type} [Group H] [TopologicalSpace H] (ρ : Translations k H)
  {α : Type*} {l : Filter α}

namespace Pt
variable (z : B.Pt) (y y' : B.Rat) (A A' : F.Sub Unit) (Y Y' : B.κ.Sub Unit)

@[simp] theorem type_move (g) : (z.move ρ g).type (A, Y) = z.type (ρ.toAction g A, Y) := rfl

@[simp] theorem type_down (w : z.fibre.Pt) : (z.down w).type (A, Y) = w.type (A, z.j Y) := rfl

end Pt

@[simp] theorem Rat.type_move (y : B.Rat) (g A Y) : (y.move ρ g).type (A, Y) = y.type (ρ.toAction g A, Y) := rfl

@[simp] theorem Rat.move_x (y : B.Rat) (g) (A : F.Sub Unit) : (y.move ρ g).x A = y.x (ρ.toAction g A) := rfl

def _root_.SteinbergRankThree.Gauss.Translations.onType (g : H) (τ : B.Test → ℝ) (t : B.Test) : ℝ := τ (ρ.toAction g t.1, t.2)

@[simp] theorem onType_one (τ : B.Test → ℝ) : ρ.onType 1 τ = τ := by ext; simp [Translations.onType, Action.one_apply]

@[simp] theorem Arc.type_centre_down {z : B.Pt} (w : z.fibre.Arc) (A Y) : w.down.centre.type (A, Y) = w.centre.type (A, z.j Y) := rfl

end SteinbergRankThree.Gauss.Fibre
