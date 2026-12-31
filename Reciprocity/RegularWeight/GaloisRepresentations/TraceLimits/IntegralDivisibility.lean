import Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.MatricesFromTraces
import Reciprocity.RegularWeight.GaloisRepresentations.AllWeights.PairSeparation
import Reciprocity.RegularWeight.GaloisRepresentations.TraceLimits.GramDeterminantNorm
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open LocalLiftingRing (Cf OE)
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace ReductionApproximation
variable {p : ℕ} [Fact p.Prime]

def integersToTruncation₂ {E E' : Cf p} (hE : E ≤ E') (K : ℕ) : OE E →+* FramedDeformation.Trc E' K := (NormFunctor.mkT E' K).comp (NormFunctor.incO hE)

end ReductionApproximation
end WeightedShifting
end
end
section
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open LocalLiftingRing (Cf OE)
open Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
namespace WeightedShifting
namespace CoordinatesFromTraceData
section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds ReproducingEvaluationBounds GramInverseGenerators ReproducingEvaluationBounds
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

theorem dvd_of_F {E' : Cf p} {N r : ℕ} (o o' : OE E') (h : ‖toF E' o - toF E' o'‖ ≤ ‖(p : Ql p)‖ ^ r) :
    (p : FramedDeformation.Trc E' N) ^ r ∣ NormFunctor.mkT E' N o - NormFunctor.mkT E' N o' := by
  have hd : ((p : OE E') ^ r) ∣ (o - o') := LocalLiftingRing.dvd_of_norm (by push_cast; exact pow_ne_zero _ LocalLiftingRing.l_ne)
    (by push_cast; rw [norm_pow]; exact h)
  have := map_dvd (NormFunctor.mkT E' N) hd
  rwa [map_pow, map_natCast, map_sub] at this

theorem mapMatrix_matrixUnitOfPair {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (I : Fin m × Fin m) :
    f.mapMatrix (matrixUnitOfPair I) = matrixUnitOfPair I := by
  ext i j; simp only [matrixUnitOfPair, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]; split_ifs <;> simp

theorem integersToField_injective {E' : Cf p} {o o' : OE E'} (h : toF E' o = toF E' o') : o = o' :=
  Subtype.ext (congrArg (fun x : E' => (x : Ql p)) h)

theorem norm_p_pow_sub_three_le_sub_six (hy : Hy D K M) : ‖(p : Ql p)‖ ^ (M - 3 * D.a₀) ≤ ‖(p : Ql p)‖ ^ (M - 6 * D.a₀) := norm_p_pow_le_of_le (by omega)

abbrev unitMatrixProduct (I J : Fin m × Fin m) : Matrix (Fin m) (Fin m) (OE D.E') := matrixUnitOfPair I * matrixUnitOfPair J

theorem matrixUnitOfPair_mul_eq_mk_unitMatrixProduct (I J : Fin m × Fin m) (N : ℕ) (L : Fin m × Fin m) :
    (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' N)) L.1 L.2 = NormFunctor.mkT D.E' N ((unitMatrixProduct (D := D) I J) L.1 L.2) := by
  rw [← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' N) I, ← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' N) J, ← map_mul]; rfl

theorem integersToField_unitMatrixProduct (I J : Fin m × Fin m) (L : Fin m × Fin m) :
    toF D.E' ((unitMatrixProduct (D := D) I J) L.1 L.2) = (MatrixUnit D I * MatrixUnit D J) L.1 L.2 := by
  rw [show MatrixUnit D I * MatrixUnit D J = (toF D.E').mapMatrix (unitMatrixProduct (D := D) I J) by rw [map_mul, mapMatrix_matrixUnitOfPair, mapMatrix_matrixUnitOfPair]; rfl]; rfl

theorem hs_A (hy : Hy D K M) (I J L : Fin m × Fin m) :
    (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀) ∣
      sA hy I J L - (matrixUnitOfPair I * matrixUnitOfPair J : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀))) L.1 L.2 := by
  rw [matrixUnitOfPair_mul_eq_mk_unitMatrixProduct]; refine dvd_of_F _ _ ?_
  rw [integersToField_unitMatrixProduct]; exact (str_close hy I J L).trans (norm_p_pow_sub_three_le_sub_six hy)

theorem co_R (hy : Hy D K M) (g : H) (i j : Fin m) :
    (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀) ∣
      matrixOfCoordinates (cA hy g) i j - ((D.R' g).map fun o => NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE o)) i j :=
  dvd_of_F _ _ ((co_close hy g (i, j)).trans (norm_p_pow_sub_three_le_sub_six hy))

theorem co_sep (hy : Hy D K M) (g g' : H) (h : ∀ z, Cg p K (D.a (g * z)) (D.a (g' * z))) :
    matrixOfCoordinates (cA hy g) = matrixOfCoordinates (cA hy g') := by
  have hK := hy.hMK; have hM := hy.hM
  congr 1; funext I
  refine mk_eq_F _ _ ?_
  have := t_sep (core hy) g g' (pow_nonneg (norm_nonneg _) K) h I
  rw [← pow_one (InvPrimePowWeight D), weight_pow_mul_norm_prime_pow D 1 K (by omega)] at this
  exact this.trans (norm_p_pow_le_of_le (by omega))
end

section
open ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation ReproducingFormulaEvaluation GramInverseGenerators ReproducingData GramInverseGenerators ReproducingData ReproducingData ReproducingEvaluationBounds ReproducingEvaluationBounds GramInverseGenerators ReproducingEvaluationBounds
  CoordinatesFromTraceData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] {D : Dat p m H} {K M : ℕ}

theorem sum_c (I : Fin m × Fin m) : ∑ k, cF D I k • groupBasisElement (D.g₀ k) = qa D • fv D I := by
  rw [fv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul, ChangeOfBasisMatrix, Matrix.of_apply, mul_inv_cancel_left₀ (qa_ne_zero D)]

theorem unit_eq {R : Type} [CommRing R] (I L : Fin m × Fin m) :
    (matrixUnitOfPair I : Matrix (Fin m) (Fin m) R) L.1 L.2 = (Pi.single I 1 : Fin m × Fin m → R) L := by
  rw [matrixUnitOfPair, Matrix.single_apply, Pi.single_apply]
  by_cases h : L = I
  · subst h; simp
  · have : ¬ (I.1 = L.1 ∧ I.2 = L.2) := fun h' => h (Prod.ext h'.1.symm h'.2.symm)
    simp [h, this]

theorem sum_smul_matrixOfCoordinates_eq_smul_matrixUnit (hy : Hy D K M) (I : Fin m × Fin m) :
    ∑ k, NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)) • matrixOfCoordinates (cA hy (D.g₀ k)) =
      (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀ • matrixUnitOfPair I := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, matrixOfCoordinates, Matrix.of_apply, cA]
  rw [← mapMatrix_matrixUnitOfPair (NormFunctor.mkT D.E' (K - 6 * D.a₀)) I, RingHom.mapMatrix_apply, Matrix.map_apply, ← map_natCast
    (NormFunctor.mkT D.E' (K - 6 * D.a₀)) p, ← map_pow, ← map_mul]
  simp only [← map_mul, ← map_sum]
  congr 1
  apply integersToField_injective
  simp only [map_sum, map_mul, map_pow, map_natCast, coO, integersToField_ofField]
  rw [show (toF D.E') ((matrixUnitOfPair I : Matrix (Fin m) (Fin m) (OE D.E')) i j) = (matrixUnitOfPair I : Matrix (Fin m) (Fin m) D.E') i j
    by rw [← mapMatrix_matrixUnitOfPair (toF D.E') I]; rfl]
  have e1 : ∀ k, toF D.E' (NormFunctor.incO D.hE (D.c I.1 I.2 k)) = cF D I k := fun k => rfl
  simp only [e1]
  rw [show (i, j) = ((i, j) : Fin m × Fin m) from rfl]
  have := unit_eq (R := D.E') I (i, j)
  simp only at this
  rw [this, ← psi_f (core hy) I]
  have h2 := congrFun (congrArg (psD D) (sum_c (D := D) I)) (i, j)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
  exact h2

theorem mat_sum {R : Type} [CommRing R] (X : Matrix (Fin m) (Fin m) R) :
    X = ∑ I : Fin m × Fin m, X I.1 I.2 • (matrixUnitOfPair I : Matrix (Fin m) (Fin m) R) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => single_one_smul a b _

theorem exists_sum_smul_matrixOfCoordinates_eq_pow_smul (hy : Hy D K M) (X : Matrix (Fin m) (Fin m) (FramedDeformation.Trc D.E' (K - 6 * D.a₀))) :
    ∃ y : H →₀ FramedDeformation.Trc D.E' (K - 6 * D.a₀), (y.sum fun h b => b • matrixOfCoordinates (cA hy h)) =
      (p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀ • X := by
  refine ⟨∑ I : Fin m × Fin m, ∑ k, Finsupp.single (D.g₀ k)
    (X I.1 I.2 * NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k))), ?_⟩
  have ht0 : ∀ h, (0 : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) • matrixOfCoordinates (cA hy h) = 0 := fun h => zero_smul _ _
  have hta : ∀ h (b₁ b₂ : FramedDeformation.Trc D.E' (K - 6 * D.a₀)),
      (b₁ + b₂) • matrixOfCoordinates (cA hy h) = b₁ • matrixOfCoordinates (cA hy h) + b₂ • matrixOfCoordinates (cA hy h) := fun h b₁ b₂ => add_smul _ _ _
  rw [← Finsupp.sum_finsetSum_index ht0 hta]
  rw [Finset.sum_congr rfl fun I _ =>
    (Finsupp.sum_finsetSum_index (h := fun h b => b • matrixOfCoordinates (cA hy h)) ht0 hta).symm]
  have e : ∀ (I : Fin m × Fin m) k, (Finsupp.single (D.g₀ k)
      (X I.1 I.2 * NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)))).sum
      (fun h b => b • matrixOfCoordinates (cA hy h)) = X I.1 I.2 • (NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE (D.c I.1 I.2 k)) •
      matrixOfCoordinates (cA hy (D.g₀ k))) := fun I k => by rw [Finsupp.sum_single_index (ht0 _), mul_smul]
  rw [Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun k _ => e I k]
  rw [Finset.sum_congr rfl fun I _ => (Finset.smul_sum).symm]
  rw [Finset.sum_congr rfl fun I _ => by rw [sum_smul_matrixOfCoordinates_eq_smul_matrixUnit hy I, smul_comm]]
  conv_rhs => rw [mat_sum X, Finset.smul_sum]
end

section
open ReproducingData ReproducingData GramInverseGenerators ReproducingEvaluationBounds CoordinatesFromTraceData CoordinatesFromTraceData

theorem exists_coordinates_of_trace_data {p : ℕ} [Fact p.Prime] {m : ℕ} {H : Type} [Group H] (D : Dat p m H) (i₀ : Fin m)
    {K M : ℕ} (hy : Hy D K M) :
    ∃ co Λ Q lam, DeformedRegularRepresentation i₀ ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀)) ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ D.a₀)
        (fun g => NormFunctor.mkT D.E' (K - 6 * D.a₀) (D.a g)) co Λ Q lam ∧
      (∀ g, MCg ((p : FramedDeformation.Trc D.E' (K - 6 * D.a₀)) ^ (M - 6 * D.a₀)) (co g)
        ((D.R' g).map fun o => NormFunctor.mkT D.E' (K - 6 * D.a₀) (NormFunctor.incO D.hE o))) ∧
      ∀ g g', (∀ h, Cg p K (D.a (g * h)) (D.a (g' * h))) → co g = co g' := by
  refine ⟨fun g => matrixOfCoordinates (cA hy g), structureConstantMul (sA hy), qL (qA hy i₀),
    coordinateFunctional (fun I => NormFunctor.mkT D.E' (K - 6 * D.a₀) (integralTraceFunctional hy I)), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun x y => structureConstantMul_eq_mul _ _ _ _ (mul_h hy x y)
  · exact structureConstantMul_eq_one _ _ (one_h hy)
  · exact fun X Y i j => dvd_structureConstantMul_sub_mul _ _ (hs_A hy) X Y i j
  · exact fun x => qL_mul_lamL_comm _ _ _ (commute_leftMulStructureMatrix hy i₀ x)
  · exact fun Y i j => dvd_sub_mul_single_apply _ i₀ _ (fun J L => hs_A hy J (i₀, i₀) L) Y i j
  · exact fun x => val_h hy x
  · exact fun X => exists_sum_smul_matrixOfCoordinates_eq_pow_smul hy X
  · exact fun g i j => co_R hy g i j
  · exact fun g g' h => co_sep hy g g' h
end
end CoordinatesFromTraceData

theorem regularDataOfReproducingFormula_holds : RegularDataOfReproducingFormula := by
  intro p _ m a₀ i₀ H _ E R' g₀ hG c hc E' hE K M a hM hMK hTr hrep
  exact CoordinatesFromTraceData.exists_coordinates_of_trace_data ⟨E, E', hE, a₀, R', g₀, c, a⟩ i₀ ⟨hc, hM, hMK, hTr.1, hTr.2.2.2, hG, hrep⟩

end WeightedShifting

end
end
