import AnabelianGeometry.Foundations.TraceFormula.FrobeniusTrace.FrobeniusOrbits
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTracePart02
open HE HR LocalFrobenius ComapCoprimePartFixed GeometricIndexFinite FrobeniusOrbits
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem frobenius_pow_div_degree_mem (h1 : E1) (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) (hn : 1 ≤ n) (hs : s ≠ ⊤) (h : dg p H s ∣ n) :
    fr p H s ^ (n / dg p H s) ∈ H ∧ Fr p (fr p H s ^ (n / dg p H s)) s n := by
  obtain ⟨e1, e2, -⟩ := (h1 l p ka K hB H hH).2 _ hs
  rw [fr_iff hB hs e2.1] at e2
  exact ⟨H.pow_mem e1 _, (fr_iff hB hs hn).2 ⟨act_pow e2.1 _, by simpa [Nat.mul_div_cancel' h] using actsAsFrobeniusPow_pow₂ e2.2 (n / dg p H s)⟩⟩
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusTracePart02
