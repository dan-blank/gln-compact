import Mathlib
import AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.QuadraticAndSpecializationDefs

noncomputable section

open Classical Finset

namespace PadicSections.G.SpecializationOfTerms

open PadicSections.G.ThetaVarieties

variable {Ω : Type} [Field Ω] (s : Sp Ω)

theorem idx {p k k' : ℕ} (hp : 0 < p) (hk : k < p) (hk' : k' < p) {m m' : ℤ}
    (h : (p : ℤ) * m + k = (p : ℤ) * m' + k') : k = k' ∧ m = m' := by
  have h1 : (p : ℤ) * (m - m') = (k' : ℤ) - k := by linarith
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hk1 : (k : ℤ) < p := by exact_mod_cast hk
  have hk2 : (k' : ℤ) < p := by exact_mod_cast hk'
  have q1 : m - m' < 1 := by
    by_contra hh; push_neg at hh; nlinarith
  have q2 : -1 < m - m' := by
    by_contra hh; push_neg at hh; nlinarith
  have : m - m' = 0 := by omega
  rw [this, mul_zero] at h1
  constructor
  · omega
  · omega

end PadicSections.G.SpecializationOfTerms
