import Functoriality.SmallRank.GaloisRepresentations.DeterminantClasses.CurveStepStatement
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.MonodromyElements
import Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.BrauerNesbittIrreducible
import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Hypotheses

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DworkFamily.Q.FamilyRationalStructure
open DworkFamily DworkFamily.M

section lin
variable {n : ℕ} {K : Type} [Field K] (p f : ℕ) [Fact p.Prime] [CharP K p]

lemma pw (x : K) : x ^ (p ^ f) = iterateFrobenius K p f x := (iterateFrobenius_def p f x).symm

lemma fix_dot {B A : Matrix (Fin n) (Fin n) K} (hB : C.Fix (p ^ f) B) (hA : C.Fix (p ^ f) A) :
    (B * A).trace ^ (p ^ f) = (B * A).trace := by
  rw [pw]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, ← pw, hB _ _, hA _ _]

lemma fix_tr {A : Matrix (Fin n) (Fin n) K} (hA : C.Fix (p ^ f) A) : A.trace ^ (p ^ f) = A.trace := by
  rw [pw]
  simp only [Matrix.trace, Matrix.diag, map_sum, ← pw, hA _ _]

lemma one_add (v w : Fin n → K) (hv : ∀ i, v i ^ (p ^ f) = v i) (hw : ∀ i, w i ^ (p ^ f) = w i)
    (h0 : w ⬝ᵥ v = 0) (B : Matrix (Fin n) (Fin n) K) :
    C.Fix (p ^ f) (1 + Matrix.vecMulVec v w) ∧ (1 + Matrix.vecMulVec v w).det = 1 ∧
      (1 + Matrix.vecMulVec v w).trace = n ∧
      (B * (1 + Matrix.vecMulVec v w)).trace = B.trace + w ⬝ᵥ (B *ᵥ v) := by
  refine ⟨fun i j => ?_, ?_, ?_, ?_⟩
  · rw [pw]
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, map_add, map_mul, ← pw, hv, hw]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  · rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow, h0, add_zero]
  · rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_vecMulVec, dotProduct_comm, h0]
    simp
  · rw [mul_add, mul_one, Matrix.trace_add, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

lemma exA (hn : (n : K) ≠ 0) (B : Matrix (Fin n) (Fin n) K) (hB0 : B ≠ 0) :
    ∃ A : Matrix (Fin n) (Fin n) K, C.Fix (p ^ f) A ∧ A.det = 1 ∧ A.trace ≠ 0 ∧ (B * A).trace ≠ 0 := by
  have key : ∀ v w : Fin n → K, (∀ i, v i ^ (p ^ f) = v i) → (∀ i, w i ^ (p ^ f) = w i) → w ⬝ᵥ v = 0 →
      B.trace + w ⬝ᵥ (B *ᵥ v) ≠ 0 →
      ∃ A : Matrix (Fin n) (Fin n) K, C.Fix (p ^ f) A ∧ A.det = 1 ∧ A.trace ≠ 0 ∧ (B * A).trace ≠ 0 := by
    intro v w hv hw h0 hne
    obtain ⟨a, b, c, d⟩ := one_add p f v w hv hw h0 B
    exact ⟨_, a, b, by rw [c]; exact hn, by rw [d]; exact hne⟩
  have hz : (0 : K) ^ (p ^ f) = 0 := zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hs1 : ∀ (i : Fin n) k, (Pi.single i (1 : K) : Fin n → K) k ^ (p ^ f) = (Pi.single i (1 : K) : Fin n → K) k := by
    intro i k
    by_cases h : k = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h, hz]
  by_cases ht : B.trace = 0
  swap
  · exact key 0 0 (fun _ => hz) (fun _ => hz) (by simp) (by simpa using ht)
  by_cases h1 : ∃ i j, i ≠ j ∧ B j i ≠ 0
  · obtain ⟨i, j, hij, hb⟩ := h1
    refine key (Pi.single i 1) (Pi.single j 1) (hs1 i) (hs1 j) ?_ ?_
    · simp [hij]
    · simpa [ht] using hb
  push Not at h1
  by_cases h2 : ∃ i j, B i i ≠ B j j
  · obtain ⟨i, j, hb⟩ := h2
    have hij : i ≠ j := fun h => hb (by rw [h])
    refine key (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 - Pi.single j 1) ?_ ?_ ?_ ?_
    · intro k
      simp only [Pi.add_apply]
      rw [pw, map_add, ← pw, ← pw, hs1, hs1]
    · intro k
      simp only [Pi.sub_apply]
      rw [pw, map_sub, ← pw, ← pw, hs1, hs1]
    · simp [hij, hij.symm]
    · simp [Matrix.mulVec_add, ht, h1 i j hij, h1 j i hij.symm]
      intro h
      exact hb (by linear_combination h)
  push Not at h2
  exfalso
  have hn0 : n ≠ 0 := fun h => hn (by simp [h])
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
  have hB : B = B i₀ i₀ • (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    by_cases h : i = j
    · subst h; simp [h2 i i₀]
    · simp [Matrix.one_apply_ne h, h1 j i (Ne.symm h)]
  have : (n : K) * B i₀ i₀ = 0 := by
    rw [hB, Matrix.trace_smul, Matrix.trace_one] at ht
    simpa [mul_comm] using ht
  have hb0 : B i₀ i₀ = 0 := (mul_eq_zero.1 this).resolve_left hn
  exact hB0 (by rw [hB, hb0, zero_smul])
end lin

end DworkFamily.Q.FamilyRationalStructure
