import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.AuxiliaryFunction.Basic

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.I
open MvPolynomial
open SiegelZilberPink.ScaleAuxiliaryFunction

section
variable {σ L : Type} [Field L] [CharZero L] {m X Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L}
  {ev : IntegralClosureRat T →+* ℂ}

theorem model_coord_mem_ratIntegralClosure (h : Model S X Z T ξ ev N) (i) : ξ i ∈ IntegralClosureRat T := by
  have := mul_mem (ratCast_mem_integralClosureRat T (N : ℚ)⁻¹) (h.hs i).aq
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this

theorem xi_bd (h : Model S X Z T ξ ev N) (φ : IntegralClosureRat T →+* ℂ) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ∀ i, ‖val φ (T i)‖ ≤ ρ) (i) : ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := by
  have := (h.hs i).2 φ ρ h1 h2
  rw [val_mul φ (natCast_mem _ N) (model_coord_mem_ratIntegralClosure h i), norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simpa using Nat.succ_le_of_lt h.pos)).trans this

theorem natDegree_minpoly_le_finrank_adjoin {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {a}
    (ha : a ∈ IntermediateField.adjoin K (Set.range ξ)) :
    (minpoly K a).natDegree ≤ Module.finrank K (IntermediateField.adjoin K (Set.range ξ)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range ξ) fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
    (⟨a, ha⟩ : IntermediateField.adjoin K (Set.range ξ)))).ge.trans
    (minpoly.natDegree_le _)

theorem deg_le (h : Model S X Z T ξ ev N) {a} (ha : a ∈ IntermediateField.adjoin (K0 T) (Set.range ξ)) :
    deg T a ≤ X := by
  have := h.basis.isAlgebraic_field
  exact (natDegree_minpoly_le_finrank_adjoin ha).trans h.rank

end

theorem ps_prod {ι σ : Type} (s : Finset ι) (k : ι → σ) : PS (∏ c ∈ s, X (k c)) s.card 1 :=
  fun t ρ _ h => by
    simp only [map_prod, aeval_X, norm_prod, one_mul, ← Finset.prod_const]
    gcongr with c
    exact h _

end SiegelZilberPink.SiegelHeightBound.I
