import GaussianModel.RankTwo.Automorphic.Ideals.WienerIkehara

noncomputable section
namespace Automorphic.Primes
open Filter Topology Finset ComplexConjugate
open Complex (I)
variable {F : Type} [Field F] [NumberField F] {g g' b t : Place F → ℂ} {h : Place F → ℝ} {τ u m ℓ : ℝ} {r q : ℂ} {v : Place F}

def osc (τ : ℝ) (v : Place F) : ℂ := (pnorm v : ℂ) ^ (τ * I)

theorem osc_eq_exp_log_pnorm_mul_I : osc τ v = Complex.exp ((τ * Real.log (pnorm v) : ℝ) * I) := by
  rw [osc, Complex.cpow_def_of_ne_zero (mod_cast (one_lt_pnorm v).ne_bot)]; push_cast; ring_nf

@[simp] theorem norm_osc_eq_one : ‖osc τ v‖ = 1 := by rw [osc_eq_exp_log_pnorm_mul_I, Complex.norm_exp_ofReal_mul_I]

@[simp] theorem oscillation_zero : osc 0 v = 1 := by simp [osc]

theorem oscillation_neg₂ : osc (-τ) v = conj (osc τ v) := by simp [osc_eq_exp_log_pnorm_mul_I, ← Complex.exp_conj, -Complex.natCast_log]

theorem residue_finite (e : ∀ᶠ v in degOne F, g v = 0) : Residue g τ 0 := by
  obtain ⟨S, o⟩ := (eventually_outside (eventually_degOne.1 e)).exists
  refine ⟨fun s => ∑ v ∈ S, primeWeight v * Complex.exp (-s * Real.log (pnorm v)) * g v, _, Continuous.continuousWithinAt (by fun_prop), fun s _ => ?_⟩
  rw [zero_div, zero_add]
  exact hasSum_sum_of_ne_finset_zero fun v n => by by_cases P : (pnorm v).Prime <;> simp [primeWeight, P, o v n]

theorem residue_congr (k : Residue g τ r) (e : ∀ᶠ v in degOne F, g v = g' v) (d : r = q := by simp) : Residue g' τ q := by
  simpa [d] using k.add (residue_finite (e.mono fun _ e => sub_eq_zero.2 e.symm))

theorem residue_sum {ι} {g : ι → Place F → ℂ} {r : ι → ℂ} (S : Finset ι) (k : ∀ i, Residue (g i) τ (r i)) :
    Residue (fun v => ∑ i ∈ S, g i v) τ (∑ i ∈ S, r i) := by
  induction S using cons_induction with
  | empty => exact residue_finite (by simp)
  | cons i S _ e => simpa only [sum_cons] using (k i).add e

end Automorphic.Primes
