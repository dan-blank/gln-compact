import GaussianModel.QuaternionForms.ModularCurves.Defs

namespace QuaternionForms.Modular.Forms
open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

variable {N Q q : ℕ} {A B W : Mat} {i j : Option (Fin q)}

theorem mul_entry (A B : Mat) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by simp [mul_apply]

@[simp] theorem det_hecke (i : Option (Fin q)) : (heckeMatrix q i).det = q := by cases i <;> simp [heckeMatrix]

structure IsAtkinLehnerMatrix (N Q : ℕ) (W : Mat) : Prop where
  det : W.det = Q
  a : (Q : ℤ) ∣ W 0 0
  c : (N : ℤ) ∣ W 1 0
  d : (Q : ℤ) ∣ W 1 1

theorem IsAtkinLehnerMatrix.of_det (h : W.det = 1) (hc : (N : ℤ) ∣ W 1 0) : IsAtkinLehnerMatrix N 1 W := ⟨h, one_dvd _, hc, one_dvd _⟩

def cosets (N q : ℕ) : Finset (Option (Fin q)) := {i | q ∣ N → i ≠ none}

end QuaternionForms.Modular.Forms
