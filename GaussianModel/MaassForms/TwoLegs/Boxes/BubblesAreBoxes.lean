import GaussianModel.MaassForms.TwoLegs.Boxes.ChangingMarks
import GaussianModel.Foundations.Theta.Boxes

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Filter Topology Finset NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine
open GaussianFoundations.Theta (radius density radiusSize density_pos isRadius tendsto_log_pnorm)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {h : ℝ} {t x : Idele F} {z : Adele F} {p : Place F} {j : ℕ} {a : F}

def Close (p : Place F) (θ : ℤ) (a b : F) : Prop := p.valuation F (b - a) ≤ .exp θ

structure Bubbling (A : Finset F) (ρ : Fˣ) (p : Place F) (θ : ℤ) (n h : ℝ) : Prop where
  n_pos : 0 < n
  h_pos : 0 < h
  one_le : 1 ≤ h * n
  valuation_le : p.valuation F ρ ≤ .exp θ
  le_card : ∀ a ∈ A, n ≤ #(A.filter (Close p θ a))
  radius : ∀ a ∈ A, ∃ ρ' : Fˣ, p.valuation F ρ' = p.valuation F ρ ∧ IsRadius (A.filter (Close p θ a)) ρ' (h ^ 2 * n * Real.log (pnorm p))

def points (t x : Idele F) (z : Adele F) : Finset F := box (t * x) (t.1 * z)

theorem tendsto_mul (t : Idele F) : Tendsto (t * ·) (Ideles.fine F) (Ideles.fine F) :=
  tendsto_comap_iff.2 (by simpa [Function.comp_def] using (tendsto_inorm (K := F)).const_mul (inorm t))

end Maass.Legs.Box
