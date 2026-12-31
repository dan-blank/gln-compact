import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.Reconstruction.KummerRelation
import AnabelianGeometry.Foundations.Curves.PRank.CartierFixedForms
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionAutomorphisms
import AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part01
import AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.Orders

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

def TowerFormPullbackInjective : Prop :=
  ∀ (p l a : ℕ) (k F E₁ E : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F]
    [Field E₁] [Algebra k E₁] [Algebra F E₁] [IsScalarTower k F E₁] [Field E] [Algebra k E]
    [Algebra E₁ E] [IsScalarTower k E₁ E], p.Prime → p ≠ 2 → l.Prime → l ≠ p → p < l ^ a →
    IsFunField k F → IsFunField k E₁ → IsFunField k E →
    ∀ c : KummerCyclicCover (k := k) (F := E₁) l E, Algebra.adjoin F {c.f} = ⊤ →
    ∀ f : F, c.f ^ (l ^ (a - 1)) = algebraMap F E₁ f →
    Module.finrank F E₁ = l ^ (a - 1) →
      ∀ η : KaehlerDifferential k F, η ≠ 0 → pull E (pull E₁ η) ≠ 0

def FormsOneDimensional : Prop :=
  ∀ (p : ℕ) (k X : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field X] [Algebra k X],
    p.Prime → IsFunField k X → ∀ θ : KaehlerDifferential k X, θ ≠ 0 →
      ∀ ω : KaehlerDifferential k X, ∃ h : X, ω = h • θ

end G
end PadicSections

end
