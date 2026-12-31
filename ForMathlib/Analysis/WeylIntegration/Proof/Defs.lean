import ForMathlib.Analysis.WeylIntegration.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate
open Science.CliqueDecomposition (LabelPair)

noncomputable section

namespace Science.WeylIntegration

abbrev Mat (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

abbrev Coords (n : ℕ) : Type := (Fin n → ℝ) × (LabelPair n → ℂ)

variable {n : ℕ}

theorem hermOfCoords_apply (x : Coords n) (i j : Fin n) :
    (hermOfCoords x : Mat n) i j = if h : i < j then x.2 ⟨(i, j), h⟩
      else if h' : j < i then conj (x.2 ⟨(j, i), h'⟩) else (x.1 i : ℂ) := rfl

theorem hermOfCoords_apply_self (x : Coords n) (i : Fin n) :
    (hermOfCoords x : Mat n) i i = (x.1 i : ℂ) := by
  simp [hermOfCoords_apply]

theorem hermOfCoords_apply_upper (x : Coords n) (p : LabelPair n) :
    (hermOfCoords x : Mat n) p.1.1 p.1.2 = x.2 p := by
  simp [hermOfCoords_apply, p.2]

def toMat : Coords n →L[ℝ] Mat n where
  toFun x := (hermOfCoords x : Mat n)
  map_add' := by
    intro x y
    ext i j
    simp only [Matrix.add_apply, hermOfCoords_apply]
    split_ifs <;> simp
  map_smul' := by
    intro c x
    ext i j
    simp only [Matrix.smul_apply, hermOfCoords_apply]
    split_ifs <;> simp
  cont := by
    refine continuous_matrix fun i j => ?_
    simp only [hermOfCoords_apply]
    split_ifs <;> fun_prop

@[simp] theorem toMat_apply (x : Coords n) : toMat x = (hermOfCoords x : Mat n) := rfl

def ofMat : Mat n →L[ℝ] Coords n where
  toFun A := (fun i => (A i i).re, fun p => A p.1.1 p.1.2)
  map_add' := by intro x y; ext <;> simp
  map_smul' := by intro c x; ext <;> simp
  cont := by
    refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun p => ?_)
    · exact Complex.continuous_re.comp (continuous_id.matrix_elem i i)
    · exact continuous_id.matrix_elem _ _

theorem ofMat_apply (A : Mat n) : ofMat A = (fun i => (A i i).re, fun p => A p.1.1 p.1.2) := rfl

theorem ofMat_toMat (x : Coords n) : ofMat (toMat x) = x := by
  rw [ofMat_apply]
  ext
  · simp [hermOfCoords_apply_self]
  · simp [hermOfCoords_apply_upper]

theorem toMat_ofMat {A : Mat n} (hA : A.IsHermitian) : toMat (ofMat A) = A := by
  ext i j
  rw [toMat_apply, hermOfCoords_apply, ofMat_apply]
  split_ifs with h h'
  · rfl
  · exact hA.apply i j
  · obtain rfl : i = j := le_antisymm (not_lt.1 h') (not_lt.1 h)
    exact hA.coe_re_apply_self i

def hermHomeo : Coords n ≃ₜ Herm n where
  toFun := hermOfCoords
  invFun H := ofMat (H : Mat n)
  left_inv := fun x => ofMat_toMat x
  right_inv := fun H => Subtype.ext (toMat_ofMat (Herm.isHermitian H))
  continuous_toFun := Continuous.subtype_mk toMat.continuous _
  continuous_invFun := ofMat.continuous.comp continuous_subtype_val

end Science.WeylIntegration
