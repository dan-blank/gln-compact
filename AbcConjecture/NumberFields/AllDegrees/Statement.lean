import AbcConjecture.NumberFields.Foundations.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField IsDedekindDomain Module

def logRootDisc (F : Type) [Field F] [NumberField F] : ℝ := Real.log |(discr F : ℝ)| / finrank ℚ F

def threshold (B : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  B * ((1 + Real.log (finrank ℚ F)) ^ B + logRootDisc F)

def AllDegrees : Prop := ∀ ε > 0, ∃ A : ℝ, ∀ d : ℕ, AbcVojtaHyperbolicity.HeightBoundAtDegree d ε A

def ThresholdLaws : Prop := ∀ (F : Type) [Field F] [NumberField F], 0 ≤ logRootDisc F ∧
  (∀ B B' : ℕ, B ≤ B' → threshold B F ≤ threshold B' F) ∧ (∀ B : ℕ, (B : ℝ) ≤ threshold B F) ∧
  (∀ B c : ℕ, c ≤ B → B * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDisc F) ≤ threshold B F) ∧
  ∀ B c : ℕ, c * threshold B F ≤ threshold (c * B) F

end AbcNumberFields.DegreeFree
