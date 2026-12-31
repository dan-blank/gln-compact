import ZilberPink.Siegel.HeightBound.Branches.Basic
import ZilberPink.Siegel.IdealDenominators.ThetaDecay
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

theorem deg_le {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : IntegralClosureRat T →+* F} (Mo : Model S X Z T ξ ev N) (i : Fin m) : ScaleAuxiliaryFunction.deg T (N * ξ i) ≤ X := by
  have := Mo.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := K0 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (K0 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := K0 T) a).trans Mo.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem root_val {σ L : Type} [Field L] {T : σ → L} (φ : IntegralClosureRat T →+* ℂ) {a : L} (h : a ∈ IntegralClosureRat T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (intPolyEval T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, intPolyEval T f ∈ IntegralClosureRat T := ScaleAuxiliaryFunction.aeval_mem (IntegralClosureRat T) (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T)
  rw [Polynomial.eval₂_eq_sum_range, ScaleAuxiliaryFunction.val_sum φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), ScaleAuxiliaryFunction.val_zero] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ScaleAuxiliaryFunction.val_mul φ (h2 _) (pow_mem h k), ScaleAuxiliaryFunction.jZ_eq_aeval, ScaleAuxiliaryFunction.val_pow φ h, ScaleAuxiliaryFunction.val_aeval φ (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T)]; rfl

end SiegelZilberPink.SiegelHeightBound.R
