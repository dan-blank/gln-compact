import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Defs
import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology Maass Half Lam
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {f f' : AffineLeaf → Cl} {z : Hs} {n r R : ℕ} {ρ τ B : ℝ≥0}

def exponents (r : ℕ) : Finset (Fin 3 →₀ ℕ) := (Finsupp.finite_of_degree_lt r).toFinset

@[simp] theorem mem_exponents {e} : e ∈ exponents r ↔ e.degree < r := Set.Finite.mem_toFinset _

def upIdx : (Fin 3 →₀ ℕ) ≃ (Var (Fin 3 → Cl) →₀ ℕ) := Finsupp.equivCongrLeft (Equiv.sigmaPUnit _).symm

@[simp] theorem upIdx_apply (e v) : upIdx e v = e v.1 := rfl

@[simp] theorem degree_upIdx (e) : (upIdx e).degree = e.degree := by simp [Finsupp.degree_eq_sum, Fintype.sum_sigma]

@[simp] theorem fibreCoeff_zero (e) : fibreCoeff e 0 = 0 := fibreCoeff_sum ∅ 0 e

@[simp] theorem boxPoly_zero_left (r z f) : boxPoly 0 r z f = 0 := funext fun _ => Finset.sum_eq_zero fun d => nomatch d.2

@[simp] theorem boxPoly_zero_right (n z f) : boxPoly n 0 z f = 0 :=
  funext fun _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun d => nomatch d.2

theorem isOper_slide (a) : IsOper fun (_ : σ) (f : AffineLeaf → Cl) y => f (slide a y) := (isFn_slide (𝕜 := ⊥) a).isOper

end SteinbergRankThree.Coordinates.Theta
