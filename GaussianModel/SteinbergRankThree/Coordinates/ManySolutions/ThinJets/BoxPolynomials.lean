import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.MarkedTests
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.HasseDerivative
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Thin
open Half MvPolynomial Matrix IsUltrametricDist

variable [Datum] {ν ι κ : Type} {n L : ℕ} {c : Cl} {s t : ℝ} {f g : MvPolynomial ν Cl} {𝕜 : Coef}

variable [Fintype ν]

omit [Datum] in
@[simp] theorem boxExponent_apply_eq (e : ν → Fin n) (k) : expo e k = e k := rfl

def cut (n : ℕ) (x : ι → MvPolynomial ν Cl) (u : (ν → Fin n) × ι) : Cl := (x u.2).coeff (expo u.1)

variable [DecidableEq ν]

omit [Datum] [DecidableEq ν] in
theorem boxExponent_inj₂ {e d : ν → Fin n} : expo e = expo d ↔ e = d := by simp [Finsupp.ext_iff, funext_iff, Fin.ext_iff]

theorem exists_cut (x : (ν → Fin n) × ι → Cl) : ∃ y, cut n y = x :=
  ⟨fun k => ∑ e, monomial (expo e) (x (e, k)), by ext u; simp [cut, coeff_sum, boxExponent_inj₂]⟩

end SteinbergRankThree.Coordinates.Many.Thin
