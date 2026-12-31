import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.R
open IntermediateField Polynomial ProPGrothendieck.AbsoluteGenusZero IsUltrametricDist ProPGrothendieck.CurveTowers.R
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (Qb p)} {E b n d i M A κ : ℕ} {ϖ β ω t w : Qb p} {Ψ a P : (Qb p)[X]} {R : Set (Qb p)} {γ l ε : ℝ}
theorem valuation_ge_eval_of_coeff (w1 : HasValuationEq w l) (l0 : 0 ≤ l) (g : γ + l ≤ 1) (h : ∀ m : ℕ, ‖P.coeff m‖ ≤ 1 ∧ ((m + 1) * l ≤ 1 → ValuationAtLeast₂ (P.coeff m) γ)) : ValuationAtLeast₂ (P.eval w) γ := by
  rw [eval_eq_sum_range]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => ?_
  have e : ‖w ^ m‖ = (p : ℝ) ^ (-(m * l)) := by rw [norm_pow, w1, prime_rpow_neg_pow]
  by_cases o : (m + 1) * l ≤ 1
  · exact r2_mul ((h m).2 o) (by rw [e]; simpa using (prime_rpow_neg_le_rpow_neg_iff (p := p)).2 (show 0 ≤ m * l by positivity))
  · rw [mul_comm]
    exact r2_mul (e ▸ prime_rpow_neg_le_rpow_neg_iff.2 (by linarith)) (h m).1
theorem norm_teichmuller_eq_one (h : PadicElementCondition t) (o : t ≠ 0) : ‖t‖ = 1 := by
  refine (c2_t1 h).antisymm ?_
  obtain ⟨k, a, e⟩ := h
  have := c2_t1 (t := t⁻¹) ⟨k, a, by rw [inv_pow, e]⟩
  rwa [norm_inv, inv_le_one₀ (norm_pos_iff.2 o)] at this
end
end ProPGrothendieck.CurveTowers.T.R
