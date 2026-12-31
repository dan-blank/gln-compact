import ZilberPink.Siegel.HeightBound.HodgeTensors.HolomorphicEquation
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def piE (D : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) : Module.End ℝ (MatrixTensorSquare₂ g ℝ) := (-(1 / 64) : ℝ) • ((D * D + (20 : ℝ) • 1) * D ^ 2)

open Polynomial in
theorem projector_idempotent_and_mul_eq (D : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) (h : D * (D ^ 2 + 4) * (D ^ 2 + 16) = 0) :
    piE D * piE D = piE D ∧ D * piE D = D := by
  have ev : ∀ p q : ℝ[X], (∀ z : ℝ, p.eval z = q.eval z) → aeval D p = aeval D q :=
    fun p q h => by rw [Polynomial.funext h]
  have e0 : piE D = aeval D (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)) := by
    simp only [piE, aeval_mul, aeval_add, aeval_X_pow, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have e1 : aeval D (X * (X ^ 2 + 4) * (X ^ 2 + 16) : ℝ[X]) = 0 := by
    simpa only [aeval_mul, aeval_add, aeval_X_pow, aeval_X, map_ofNat] using h
  have e2 := ev (X * (C (-(1 / 64) : ℝ) * ((X * X + C 20) * X ^ 2)))
    (X + C (-(1 / 64) : ℝ) * (X * (X ^ 2 + 4) * (X ^ 2 + 16))) fun z => by
      simp only [eval_mul, eval_add, eval_pow, eval_X, eval_C, eval_ofNat]; ring
  rw [aeval_mul, ← e0, aeval_add, aeval_mul, e1, mul_zero, add_zero, aeval_X] at e2
  refine ⟨?_, e2⟩
  conv_lhs => lhs; rw [piE]
  rw [smul_mul_assoc, pow_two, mul_assoc, mul_assoc, e2, ← pow_two]
  rfl

theorem projector_apply_eq_polynomial (D : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) (y : MatrixTensorSquare₂ g ℝ) :
    piE D y = (-(1 / 64) : ℝ) • (D (D (D (D y))) + (20 : ℝ) • D (D y)) := by
  simp only [piE, pow_two, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply]

theorem continuous_adTensorDifference {y : Mat g ℝ → MatrixTensorSquare₂ g ℝ} (h : Continuous y) : Continuous fun a => AdTensorDifference a a (y a) := by
  have h1 : Continuous fun a : Mat g ℝ => adT a := (adL ℝ (g := g)).continuous_of_finiteDimensional
  exact (h1.matrix_mul h).sub (h.matrix_mul h1)

theorem continuous_projector_adTensorDifference (y : MatrixTensorSquare₂ g ℝ) : Continuous fun a : Mat g ℝ => piE (AdTensorDifference a a) y := by
  simp only [projector_apply_eq_polynomial]
  have h2 := continuous_adTensorDifference (continuous_adTensorDifference (continuous_const (y := y)))
  exact ((continuous_adTensorDifference (continuous_adTensorDifference h2)).add (h2.const_smul (20 : ℝ))).const_smul (-(1 / 64) : ℝ)

theorem idem_zero {n : ℕ} (x : Fin n → MatrixTensorSquare₂ g ℝ) (π : Module.End ℝ (MatrixTensorSquare₂ g ℝ)) (hπ : π * π = π)
    (hst : ∀ i, π (x i) ∈ Submodule.span ℝ (Set.range x)) (K ε : ℝ)
    (hK : ∀ (t : Fin n → ℝ) (μ : ℝ), Bd μ (∑ i, t i • x i) → ∀ i, |t i| ≤ K * μ) (hε : n * (K * ε) < 1)
    (h : ∀ i, Bd ε (π (x i))) (i : Fin n) : π (x i) = 0 := by
  choose t ht using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hst i)
  have h1 : ∀ i j, |t i j| ≤ K * ε := fun i => hK _ _ (by rw [ht]; exact h i)
  ext p q
  have h2 : ∀ i, |π (x i) p q| ≤ K * ε * ∑ j, |π (x j) p q| := by
    intro i
    have e : π (x i) = ∑ j, t i j • π (x j) := by
      conv_lhs => rw [← hπ, Module.End.mul_apply, ← ht i, map_sum]
      simp only [map_smul]
    rw [e, Matrix.sum_apply, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (h1 i j) (abs_nonneg _)
  have h3 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => h2 i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  have h4 : 0 ≤ ∑ j, |π (x j) p q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 : ∑ j, |π (x j) p q| = 0 := le_antisymm (by nlinarith) h4
  exact abs_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h5 i (Finset.mem_univ _))

def unc : MatrixTensorSquare₂ g ℝ →ₗ[ℝ] (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g) → ℝ where
  toFun y a := y a.1 a.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem gram_abs_coeff_le_of_entryBound_sum {n : ℕ} {B K : ℝ}
    (hg : ∀ x : Fin n → (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g) → ℤ, (∀ i a, |(x i a : ℝ)| ≤ B) →
      LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
        ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ K * μ)
    (x : Fin n → MatrixTensorSquare₂ g ℤ) (hx : ∀ i, Bd B (x i)) (hli : LinearIndependent ℝ fun i => tR (x i))
    (t : Fin n → ℝ) (μ : ℝ) (h : Bd μ (∑ i, t i • tR (x i))) : ∀ i, |t i| ≤ K * μ := by
  refine hg (fun i a => x i a.1 a.2) (fun i a => ?_)
    (hli.map' unc (LinearMap.ker_eq_bot'.2 fun z hz => by ext p q; exact congrFun hz (p, q))) t μ fun a => ?_
  · have h1 := hx i a.1 a.2
    rwa [Int.norm_eq_abs] at h1
  · have h1 := h a.1 a.2
    simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tR, Matrix.map_apply, Real.norm_eq_abs] using h1

theorem small_at (γ : Sp g) (a : Mat g ℝ) (v : MatrixTensorSquare₂ g ℤ) {B E η m : ℝ} (hm : m = Fintype.card (SymplecticIndex g × SymplecticIndex g))
    (hB : 2 ≤ B) (ha : Bd B a) (b1 : Bd E (AdjointTensor γ)) (b2 : Bd E (AdjointTensor γ⁻¹))
    (h1 : Bd η ((AdTensorDifference (AdR ℝ γ⁻¹ a) (AdR ℝ γ⁻¹ a) ^ 2) (tR v))) :
    Bd ((16 * m ^ 2 + 20) * B ^ 2 * (m * (m * (E * η) * E))) (piE (AdTensorDifference a a) (tR (AdjointTensor γ * v * AdjointTensor γ⁻¹))) := by
  have h2 : tR (AdjointTensor γ) * (AdTensorDifference (AdR ℝ γ⁻¹ a) (AdR ℝ γ⁻¹ a) ^ 2) (tR v) * tR (AdjointTensor γ⁻¹) =
      (AdTensorDifference a a ^ 2) (tR (AdjointTensor γ * v * AdjointTensor γ⁻¹)) := by
    rw [pow_two, pow_two, Module.End.mul_apply, Module.End.mul_apply, ← Dd_AdR_conj, ← Dd_AdR_conj, adjointAction_adjointAction_inv, ← tR_mul,
      ← tR_mul]
  have c1 : Bd E (tR (AdjointTensor γ)) := bd_cast.2 b1
  have c2 : Bd E (tR (AdjointTensor γ⁻¹)) := bd_cast.2 b2
  have h3 := bd_mul (bd_mul c1 h1) c2
  have o1 := Ob_Dd_of_Bd ha
  rw [← hm] at h3 o1
  rw [h2] at h3
  have o2 := (((o1.mul o1).add (entrywiseOperatorBound_one.smul (20 : ℝ))).smul (-(1 / 64) : ℝ)).mono
    (K' := (16 * m ^ 2 + 20) * B ^ 2) (by
      rw [norm_neg, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      nlinarith [sq_nonneg (m * B)])
  rw [piE, ← smul_mul_assoc, Module.End.mul_apply]
  exact o2 _ _ h3

theorem conn_zero {X : Type} [TopologicalSpace X] {𝒯 : Set X} (hc : IsPreconnected 𝒯) {n : ℕ}
    (u : X → Fin n → MatrixTensorSquare₂ g ℝ) (hu : ∀ i, ContinuousOn (fun t => u t i) 𝒯) {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ t ∈ 𝒯, (∀ i, Bd ε (u t i)) → ∀ i, u t i = 0) {t₀ : X} (h₀ : t₀ ∈ 𝒯) (h0 : ∀ i, u t₀ i = 0) :
    ∀ t ∈ 𝒯, ∀ i, u t i = 0 := by
  let f : X → ℝ := fun t => ∑ a : Fin n × (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g), ‖u t a.1 a.2.1 a.2.2‖
  have hfc : ContinuousOn f 𝒯 := continuousOn_finset_sum _ fun a _ =>
    ((continuous_id.matrix_elem a.2.1 a.2.2).norm).comp_continuousOn (hu a.1)
  have hf1 : ∀ t ∈ 𝒯, f t ≤ ε → ∀ i, u t i = 0 := fun t ht h => hz t ht fun i p q =>
    le_trans (Finset.single_le_sum (f := fun a : Fin n × (SymplecticIndex g × SymplecticIndex g) × (SymplecticIndex g × SymplecticIndex g) => ‖u t a.1 a.2.1 a.2.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (i, p, q))) h
  have hf2 : ∀ t, (∀ i, u t i = 0) → f t = 0 :=
    fun t h => Finset.sum_eq_zero fun a _ => by rw [h, Matrix.zero_apply, norm_zero]
  intro t ht
  refine hf1 t ht ?_
  by_contra h
  obtain ⟨s, hs, h2⟩ := hc.intermediate_value h₀ ht hfc
    (show ε ∈ Set.Icc (f t₀) (f t) from ⟨by rw [hf2 t₀ h0]; exact hε.le, (not_le.1 h).le⟩)
  rw [hf2 s (hf1 s hs h2.le)] at h2
  exact hε.ne h2

end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
