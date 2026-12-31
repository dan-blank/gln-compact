import AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.GeometricIndexFinite
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOrbits
open HE HR LocalFrobenius ComapCoprimePartFixed GeometricIndexFinite
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem actsAsFrobeniusPow_pow₂ (h : ActsOnConstantsAsFrobeniusPow p g n) (k : ℕ) : ActsOnConstantsAsFrobeniusPow p (g ^ k) (n * k) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact actsAsFrobeniusPow_mul₂ ih h
theorem act_pow (h : act g s = s) (k : ℕ) : act (g ^ k) s = s := by
  induction k with
  | zero => rw [pow_zero, act_one]
  | succ k ih => rw [pow_succ, act_mul, h, ih]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOrbits
