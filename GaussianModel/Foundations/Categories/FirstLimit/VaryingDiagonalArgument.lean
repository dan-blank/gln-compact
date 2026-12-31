import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Categories.Completion.Basic

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Filter Topology Statement Bridge
variable {κ : Type} [Finite κ] {x r r' c c' δ δ' : ℝ}

namespace LimitCategory.SumTo
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} {Λ : LimitCategory C ξ} {F : TameSeq C ξ} {R : ∀ n, SumSubobject (F.obj n) κ}
  {Y : SumSubobject (Λ.lim.obj F) κ} (h : Λ.SumTo R Y)
include h

theorem up (Q : TameSeq C ξ) : Λ.SumTo (F := Q ⊗ F) (fun n => up (Q.obj n) (R n)) (Bridge.push (μ Λ.lim Q F) (up _ Y)) :=
  (congrArg _ ((pushHom _).map_reindex ..)).mpr (((Λ.sumTo_top (F := Q)).tensor h).reindex (.punitProd κ))

end LimitCategory.SumTo
end GaussianFoundations.Cat
