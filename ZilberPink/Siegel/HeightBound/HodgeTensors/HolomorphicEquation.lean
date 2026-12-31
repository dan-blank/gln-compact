import ZilberPink.Siegel.HeightBound.Endomorphisms.TensorBounds
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open SiegelZilberPink.SiegelHeightBound.G
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section ob
variable {R : Type} [NormedCommRing R] [NormOneClass R]
def EntrywiseOperatorBound (K : ℝ) (E : Module.End R (MatrixTensorSquare₂ g R)) : Prop := ∀ μ y, Bd μ y → Bd (K * μ) (E y)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.mono {K K' : ℝ} {E : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (hK : K ≤ K') : EntrywiseOperatorBound K' E :=
  fun μ y hy p q => (h μ y hy p q).trans (mul_le_mul_of_nonneg_right hK ((norm_nonneg _).trans (hy p q)))
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.mul {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K * K') (E * E') :=
  fun μ y hy => by rw [mul_assoc]; exact h _ _ (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.add {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K + K') (E + E') :=
  fun μ y hy => by rw [add_mul]; exact bd_add (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.sub {K K' : ℝ} {E E' : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (h' : EntrywiseOperatorBound K' E') : EntrywiseOperatorBound (K + K') (E - E') :=
  fun μ y hy => by rw [add_mul]; exact bd_sub (h μ y hy) (h' μ y hy)
omit [NormOneClass R] in
theorem EntrywiseOperatorBound.smul {K : ℝ} {E : Module.End R (MatrixTensorSquare₂ g R)} (h : EntrywiseOperatorBound K E) (r : R) : EntrywiseOperatorBound (‖r‖ * K) (r • E) :=
  fun μ y hy p q => by
    rw [mul_assoc]
    exact (norm_mul_le r (E y p q)).trans (mul_le_mul_of_nonneg_left (h μ y hy p q) (norm_nonneg _))
omit [NormOneClass R] in
theorem entrywiseOperatorBound_one : EntrywiseOperatorBound 1 (1 : Module.End R (MatrixTensorSquare₂ g R)) := fun μ y hy => by rwa [one_mul]
theorem Ob_Dd_of_Bd {a : ℝ} {x : Mat g R} (h : Bd a x) : EntrywiseOperatorBound (4 * Fintype.card (SymplecticIndex g × SymplecticIndex g) * a) (AdTensorDifference x x) :=
  fun μ y hy => bd_mono (bd_sub (bd_mul (entryBound_adTensor h) hy) (bd_mul hy (entryBound_adTensor h))) (le_of_eq (by ring))
end ob

theorem entrywiseOperatorBound_cubic {K : ℝ} {E : Module.End ℂ (MatrixTensorSquare₂ g ℂ)} (h : EntrywiseOperatorBound K E) : EntrywiseOperatorBound ((K + 4) ^ 3) (pl3 E) := by
  have h0 : EntrywiseOperatorBound (K + 4) E := h.mono (by linarith)
  have h1 : EntrywiseOperatorBound (K + 4) (E - (2 * I) • 1) := (h.sub (entrywiseOperatorBound_one.smul _)).mono (by simp; norm_num)
  have h2 : EntrywiseOperatorBound (K + 4) (E - (4 * I) • 1) := (h.sub (entrywiseOperatorBound_one.smul _)).mono (by simp)
  exact ((h0.mul h1).mul h2).mono (le_of_eq (by ring))

theorem Dd_commutator {R : Type} [CommRing R] (a b : Mat g R) :
    AdTensorDifference a a * AdTensorDifference b b - AdTensorDifference b b * AdTensorDifference a a = AdTensorDifference (a * b - b * a) (a * b - b * a) := by
  ext1 y
  simp only [LinearMap.sub_apply, Module.End.mul_apply, adTensorDifference_apply, adTensor_commutator]
  noncomm_ring
theorem Dd_smul_smul {R : Type} [CommRing R] (r : R) (a : Mat g R) : AdTensorDifference (r • a) (r • a) = r • AdTensorDifference a a := by
  ext1 y
  simp only [LinearMap.smul_apply, adTensorDifference_apply, adTensor_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
theorem Dd_map_ofReal (a : Mat g ℝ) (y : MatrixTensorSquare₂ g ℝ) : AdTensorDifference (toC a) (toC a) (y.map ofReal) = (AdTensorDifference a a y).map ofReal := by
  have h : (adT a).map ofReal = adT (toC a) := adTensor_map ofRealHom a
  have m : ∀ u v : MatrixTensorSquare₂ g ℝ, (u * v).map ofReal = u.map ofReal * v.map ofReal :=
    fun u v => Matrix.map_mul (f := ofRealHom)
  rw [adTensorDifference_apply, adTensorDifference_apply, ← h, ← m, ← m]
  ext p q
  simp

def HolomorphicComplexStructure (τ : Pt g) : Mat g ℂ := fromBlocks ((-I) • 1) ((2 * I) • τ) 0 (I • 1)

theorem Jh_mul_self (τ : Pt g) : HolomorphicComplexStructure τ * HolomorphicComplexStructure τ = -1 := by
  rw [HolomorphicComplexStructure, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
    smul_zero, add_zero, zero_add, smul_smul, ← add_smul, neg_zero]
  congr 1
  · rw [neg_mul_neg, I_mul_I, neg_one_smul]
  · rw [show 2 * I * -I + I * (2 * I) = 0 by ring, zero_smul]
  · rw [I_mul_I, neg_one_smul]

theorem isSymplecticLie_Jh {τ : Pt g} (h : τ.IsSymm) : IsSymplecticLie (HolomorphicComplexStructure τ) := by
  rw [IsSymplecticLie, HolomorphicComplexStructure, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
  simp [h.eq]

theorem Jh_commutator_complexStructure (l1 : L1) {τ : Pt g} (hτ : τ ∈ siegel g) :
    HolomorphicComplexStructure τ * toC (cx τ) - toC (cx τ) * HolomorphicComplexStructure τ = (2 * I) • (toC (cx τ) - HolomorphicComplexStructure τ) := by
  obtain ⟨-, hsp, -, -, hc⟩ := (l1 g).1 τ hτ
  have h1 : toC (cx τ) * fromRows τ (1 : Pt g) = I • fromRows τ (1 : Pt g) := (hc _).2 rfl
  have h2 : HolomorphicComplexStructure τ + I • 1 = fromRows τ (1 : Pt g) * fromCols (0 : Pt g) ((2 * I) • (1 : Pt g)) := by
    rw [fromRows_mul_fromCols, HolomorphicComplexStructure, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
    simp [two_mul, add_smul, Matrix.mul_add]
  have h3 : toC (cx τ) * (HolomorphicComplexStructure τ + I • 1) = I • (HolomorphicComplexStructure τ + I • 1) := by
    rw [h2, ← Matrix.mul_assoc, h1, Matrix.smul_mul]
  have hJ : (J (Fin g) ℝ).map ofReal = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have h4 : (toC (cx τ))ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * toC (cx τ) = 0 := by
    have := congrArg ofRealHom.mapMatrix (show (cx τ)ᵀ * J (Fin g) ℝ + J (Fin g) ℝ * cx τ = 0 from hsp)
    rw [map_add, map_mul, map_mul, map_zero] at this
    rw [← hJ]
    exact this
  have h5 : (HolomorphicComplexStructure τ)ᵀ * J (Fin g) ℂ + J (Fin g) ℂ * HolomorphicComplexStructure τ = 0 := isSymplecticLie_Jh hτ.1
  have hJJ : J (Fin g) ℂ * J (Fin g) ℂ = -1 := J_squared _ _
  generalize toC (cx τ) = a at *
  generalize HolomorphicComplexStructure τ = b at *
  generalize J (Fin g) ℂ = w at *
  have h6 : a * b = I • (b - a) - 1 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, smul_add, smul_smul, I_mul_I, neg_one_smul] at h3
    rw [smul_sub, eq_sub_of_add_eq h3]
    abel
  have h7 : bᵀ * aᵀ * w = I • (bᵀ * w - aᵀ * w) - w := by
    rw [← transpose_mul, h6, transpose_sub, transpose_smul, transpose_sub, transpose_one, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  rw [Matrix.mul_assoc, eq_neg_of_add_eq_zero_left h4, Matrix.mul_neg, ← Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_left h5] at h7
  have h8 : b * a = I • (a - b) - 1 := by
    have h9 := congrArg (fun z => -(w * z)) h7
    simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ,
      Matrix.one_mul] at h9
    rw [h9]
    module
  rw [h6, h8]
  module

def HasEntireEntries {m n : Type} (M : SymmetricCoordinateSpace g → Matrix m n ℂ) : Prop := ∀ p q, Differentiable ℂ fun w => M w p q
theorem HasEntireEntries.mul {m n k : Type} [Fintype n] {M : SymmetricCoordinateSpace g → Matrix m n ℂ} {N : SymmetricCoordinateSpace g → Matrix n k ℂ} (h : HasEntireEntries M) (h' : HasEntireEntries N) :
    HasEntireEntries fun w => M w * N w := fun p q => by
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum fun i _ => (h p i).mul (h' i q)
theorem df_sym : HasEntireEntries (sym : SymmetricCoordinateSpace g → Pt g) := fun i j => by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dif_pos h]; exact differentiable_apply _
  · simp only [sym, of_apply, dif_neg h]; exact differentiable_apply _
theorem df_ad : HasEntireEntries fun w : SymmetricCoordinateSpace g => adT (HolomorphicComplexStructure (sym w)) := by
  have h : HasEntireEntries fun w : SymmetricCoordinateSpace g => HolomorphicComplexStructure (sym w) := by
    rintro (i | i) (j | j)
    · exact differentiable_const _
    · exact (df_sym i j).const_mul (2 * I)
    · exact differentiable_const _
    · exact differentiable_const _
  exact fun p q => ((h p.1 q.1).mul_const _).sub ((h q.2 p.2).const_mul _)
theorem HasEntireEntries.step {y : SymmetricCoordinateSpace g → MatrixTensorSquare₂ g ℂ} (h : HasEntireEntries y) (r : ℂ) :
    HasEntireEntries fun w => (AdTensorDifference (HolomorphicComplexStructure (sym w)) (HolomorphicComplexStructure (sym w)) - r • 1 : Module.End ℂ (MatrixTensorSquare₂ g ℂ)) (y w) :=
  fun p q => ((df_ad.mul h p q).sub (h.mul df_ad p q)).sub ((h p q).const_mul r)

end SiegelZilberPink.SiegelHeightBound.HodgeTensorEquation
