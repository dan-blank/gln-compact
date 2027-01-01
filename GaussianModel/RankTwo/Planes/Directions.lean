import GaussianModel.RankTwo.Planes.Basic
import GaussianModel.Foundations.Theta.Bubble.BlockMatrixSize

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Real Finset Filter NumberField IsDedekindDomain
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Theta (ratPrimes)
open NumberField.HeightOneSpectrum (adicAbv adicAbv_add_le_max adicAbv_natCast_le_one adicAbv_intCast_le_one)
open scoped MatrixGroups Nat
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {V V' : L.Div} {s w : Leg} {a h : ℝ} {p : Nat.Primes}
  {K : Type} [Field K] [NumberField K] {𝔭 : HeightOneSpectrum (𝓞 K)} {α α' : K}

theorem abs_sub_le_of_le (x : adicAbv K 𝔭 α ≤ a) (y : adicAbv K 𝔭 α' ≤ a) : adicAbv K 𝔭 (α - α') ≤ a := by
  rw [sub_eq_add_neg]; exact (adicAbv_add_le_max ..).trans (max_le x (by simpa))

abbrev Depths : Type := HeightOneSpectrum FldInt →₀ ℝ

variable {D D' : Depths} {x : FldInt} {r r' : ℕ}

def depthDiv (W : AllFields τ L) : Depths →ₗ[ℝ] L.Div := Finsupp.linearCombination ℝ fun 𝔭 => (W.wide datum.emb).div (some 𝔭)

theorem depthDiv_eq : depthDiv W D = ∑ 𝔭 ∈ D.support, D 𝔭 • (W.wide datum.emb).div (some 𝔭) := rfl
@[simp] theorem degree_depthDiv : ddeg (depthDiv W D) = D.degree / fldDeg := by
  simp [depthDiv_eq, Wide.divisorDegree_div, W.unit_wide, Finsupp.degree_apply, div_eq_mul_inv, sum_mul]

end RankTwoForms.Planes
