import AbcConjecture.NumberFields.Calculus.SubmoduleDegrees
import AbcConjecture.NumberFields.Calculus.PlaceFormDegrees

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open Claim

namespace Place
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ}

def bottom (l : L) (h : 0 < dep l) : Var dep := ⟨(l, 0), h⟩

theorem uni_coeff_zero (l : L) (h : 0 < dep l) : (uni p dep K l).coeff 0 = X (bottom l h) := by
  simp only [uni, WittVector.coeff_mk]
  exact dif_pos h

theorem X_pow_mem {l : L} {m : ℕ} (h : 0 < dep l) (hl : dep l = m + 1) (j : ℕ) :
    ((X (bottom l h) ^ p ^ m) ^ j : O K dep) ∈ dEq p dep K ω (j * ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h1 := PowerLocus.X_pow_dEq (p := p) (K := K) (ω := ω) (bottom l h) (p ^ m)
  have e : ((p ^ m : ℕ) : ℝ) * (ω l * dv p (bottom l h)) = ω l := by
    show ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l
    rw [hl]
    push_cast
    field_simp
    ring
  exact dEq_pow (e ▸ h1) j

theorem mul_pow_mul_mem [Fintype L] [DecidableEq L] (hω : ∀ l, 0 ≤ ω l) {y : Pt p L K} {Q : O K dep} (h : tr dep K y Q ∈ weightedDegreeGE p dep K ω 1) {a : ℕ}
    {θ : ℝ} (hθ : θ < a) (R R' : O K dep) : R * Q ^ a * R' ∈ indGt dep K y ω θ := by
  rw [mul_comm R, mul_assoc]
  refine indGt_mul hω ?_ _
  rw [indGt, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow]
  exact PowerLocus.dGt_of_dGe (dGe_pow h a) (by rwa [mul_one])

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {m s : ℕ}

end Place
open Place

end AbcNumberFields.BlockC
