import ArtinConjecture.GaloisFields.AutomorphicForms.SliceSquareIntegrability.FiniteComponents
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SliceL2Bound
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers

def sg (n r i : ℕ) : ℕ := if i < r then i + (n - r) else if n - r ≤ i then i - (n - r) else i

theorem blockSwapIndex_lt {n r i : ℕ} (h : 2 * r ≤ n) (hi : i < n) : sg n r i < n := by
  unfold sg; split_ifs <;> omega

theorem blockSwapIndex_blockSwapIndex {n r i : ℕ} (h : 2 * r ≤ n) (hi : i < n) : sg n r (sg n r i) = i := by
  unfold sg; split_ifs <;> omega

theorem blockSwapMatrix_apply₃ {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) (i j : Fin n) :
    blockSwapMatrix (K := K) n r i j = if j.val = sg n r i.val then 1 else 0 := by
  unfold blockSwapMatrix sg
  simp only [of_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem blockSwapMatrix_mul_self₂ {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) : blockSwapMatrix (K := K) n r * blockSwapMatrix n r = 1 := by
  ext i j
  rw [mul_apply, Finset.sum_eq_single (⟨sg n r i.val, blockSwapIndex_lt h i.2⟩ : Fin n)]
  · rw [blockSwapMatrix_apply₃ h, blockSwapMatrix_apply₃ h, one_apply]
    simp only [if_true, one_mul]
    rw [blockSwapIndex_blockSwapIndex h i.2]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun e => hij (Fin.ext e.symm)), if_neg hij]
  · intro l _ hl
    rw [blockSwapMatrix_apply₃ h i l, if_neg (fun e => hl (Fin.ext e)), zero_mul]
  · intro hh; exact absurd (Finset.mem_univ _) hh

variable {k : Fld} [NumberField k] [IsCMField k]

end ArtinGaloisProofs.SliceL2Bound
