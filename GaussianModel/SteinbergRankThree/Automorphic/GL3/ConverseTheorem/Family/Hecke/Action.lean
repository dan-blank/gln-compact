import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.RightTranslations
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Commutativity
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}
  {B B' : Poly k} {F : G k n → ℂ} {ψ : AddChar (Adele k) Circle} {y y' A : ℝ} {p₀ d : ℕ}

open MvPolynomial

namespace HeckeAction

def fixedSpace (H : Set (G k n)) : Submodule ℂ (G k n → ℂ) where
  carrier := {F | Fixed H F}
  zero_mem' _ _ _ := rfl
  add_mem' h h' a ha g := by simp [h a ha g, h' a ha g]
  smul_mem' c _ h a ha g := by simp [h a ha g]

variable {P : Submodule ℂ (G k n → ℂ)} {Φ : (G k n → ℂ) → G k n → ℂ}

theorem heckeX_mem (hP : ∀ j, ∀ F ∈ P, heckeT v j F ∈ P) (j : ℕ) : ∀ F ∈ P, heckeX v j F ∈ P := by
  induction j using Nat.strong_induction_on with | _ j ih => ?_
  intro F hF
  rw [heckeX]
  exact sub_mem (P.smul_mem _ (hP _ F hF)) (sum_mem fun i _ => ih i i.2 _ (hP _ F hF))

end HeckeAction
open HeckeAction

theorem fixed_heckeX (hF : Fixed (congruence n {v} 0) F) (w : Place k) (j : ℕ) : Fixed (congruence n {v} 0) (heckeX w j F) :=
  heckeX_mem (P := fixedSpace _) (fun j _ h => fixed_heckeT h w j) j F hF

theorem HeckeAction.fixed_foldr (hF : Fixed (congruence n {v} 0) F) (l : List (Power k)) :
    Fixed (congruence n {v} 0) (l.foldr (fun x => heckeX x.1 x.2) F) := by
  induction l with
  | nil => exact hF
  | cons x l ih => exact fixed_heckeX ih _ _

theorem fixed_act (hF : Fixed (congruence n {v} 0) F) (B : Poly k) : Fixed (congruence n {v} 0) (act B F) :=
  (fixedSpace _).sum_mem fun _ _ => (fixedSpace _).smul_mem _ (fixed_foldr hF _)

end AutomorphicGLn.Family
