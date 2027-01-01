import GaussianModel.Foundations.Categories.Frames.Charts
import GaussianModel.Foundations.Categories.FirstLimit.Basic
import GaussianModel.Foundations.Limit.Slopes

noncomputable section
namespace GaussianFoundations.Cat.Frames
open CategoryTheory MonoidalCategory Filter Topology Statement Bridge
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L L' : Lin} [World L]
  [World L'] {ξ : ℕ → ℝ} (Λ : LimitCategory (fun _ => C) ξ) (Ω : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L')
  {V : ConstSeq fun _ => C} {κ : Type} [Finite κ]

variable {Λ} in
def Converges (c : ∀ n, Chart L (V.obj n)) (d : Chart L' (Λ.strict.obj V)) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃X⦄ ⦃Y : SumSubobject _ κ⦄, Λ.SumTo (F := V.tame ξ) X Y → Ω.To (fun n => c n (X n)) (d Y)

variable {c : ∀ n, Chart L (V.obj n)} (k : ∀ n, Keeps (c n))

namespace Converges
variable {Λ Ω} {d : Chart L' (Λ.strict.obj V)} (h : Converges Ω c d)
include h k

theorem strict {U} (m : κ → (U ⟶ V)) : Ω.Strict (d (sim Λ.strict m)) :=
  ⟨_, h (Λ.sumTo_sim m), fun n => (k n).neutral (dgr_im_eq_zero (U.2.1 n) (V.2.1 n) _)⟩

end Converges
end GaussianFoundations.Cat.Frames
