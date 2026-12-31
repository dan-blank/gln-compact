import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows
import AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Generic
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.BasePointFreeTuples
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.QuadraticFunctions
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.NullValueDependence

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {τ τ' : Fin n → ℂ} {φ : Mx g ℤ}

def kk (Φ : Raw K₀ n g) (τ : Fin n → ℂ) (x : Fin (g + g) → ℂ) : Φ.ι → ℂ := fun i => Φ.Ψ i x τ 0
def ex (Φ : Raw K₀ n g) (τ : Fin n → ℂ) (x : Fin (g + g) → ℂ) : ℂ := exp (-((Φ.η τ *ᵥ x) ⬝ᵥ (Φ.P τ *ᵥ x)) / 2)
lemma normalisedTheta_eq_factor_mul_theta (x i) : kk Φ τ x i = ex Φ τ x * Φ.θ i τ (Φ.P τ *ᵥ x) := by
  simp only [kk, ex, Raw.Ψ, add_zero, dotProduct_smul, smul_eq_mul]
  congr 2; ring
lemma twistedTheta_zero (i) : kk Φ τ 0 i = Φ.θ i τ 0 := by simp [normalisedTheta_eq_factor_mul_theta, ex]
lemma eval_twistedTheta_of_isHomogeneous {H : MP Φ.ι ℂ} {e} (h : H.IsHomogeneous e) (x) : eval (kk Φ τ x) H = ex Φ τ x ^ e * frm Φ τ H (Φ.P τ *ᵥ x) := by
  rw [show kk Φ τ x = ex Φ τ x • fun i => Φ.θ i τ (Φ.P τ *ᵥ x) from funext (normalisedTheta_eq_factor_mul_theta x), D.eval_smul h]; rfl
lemma complexify_mulVec_rationalPoint (φ : Mx g ℤ) (N : ℕ) (m) : cm φ *ᵥ rq N (8 • m) = rq N (8 • φ *ᵥ m) := by
  funext i; simp [rq, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div, mul_left_comm, mul_div_assoc]
lemma th_d (hF : Φ.Fam l) (h : τ ∈ Φ.T) (i) : Differentiable ℂ (Φ.θ i τ) := fun z => (function_is_analytic hF h i z).differentiableAt
lemma frm_d (hF : Φ.Fam l) (h : τ ∈ Φ.T) (H : MP Φ.ι ℂ) : Differentiable ℂ (frm Φ τ H) := by
  unfold frm
  induction H using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul, eval_X]; exact a.mul (th_d hF h i)
lemma mv_d {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℂ) : Differentiable ℂ fun v : Fin b → ℂ => A *ᵥ v :=
  (LinearMap.toContinuousLinearMap A.mulVecLin).differentiable
lemma continuous_twistedTheta (hF : Φ.Fam l) (h : τ ∈ Φ.T) : Continuous (kk Φ τ) := continuous_pi fun i => by
  rw [show (fun x => kk Φ τ x i) = _ from funext fun x => normalisedTheta_eq_factor_mul_theta x i]
  exact Continuous.mul (by unfold ex; fun_prop) ((th_d hF h i).comp (mv_d _)).continuous
lemma th_nz (hF : Φ.Fam l) (h : τ ∈ Φ.T) (v) : ∃ i, Φ.θ i τ v ≠ 0 := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := hF.klein τ h
  simpa only [hθ] using Θ.nz v
lemma mem_thetaSpace_iff_automorphyType {z f} {e : ℕ} : f ∈ Th Φ z e ↔ IsEntireWithFactor (Φ.P z) (e • Φ.η z) f := by rw [mem_thetaSpace_iff_hasType, Nat.cast_smul_eq_nsmul]
lemma isEntireWithFactor_pow {P M : HalfPeriodMatrix g} {f} (h : IsEntireWithFactor P M f) (k : ℕ) : IsEntireWithFactor P (k • M) (f ^ k) := by
  induction k with
  | zero => exact ⟨by rw [pow_zero]; exact differentiable_const _, by simp⟩
  | succ k ih => rw [succ_nsmul, pow_succ]; exact ih.mul h
end MumfordTateTateForms.LG.LevelRing.P
