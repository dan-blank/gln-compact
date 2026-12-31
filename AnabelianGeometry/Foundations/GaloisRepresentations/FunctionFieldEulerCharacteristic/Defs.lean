import AnabelianGeometry.Foundations.Statements.PurityGLn.CosetSums
import AnabelianGeometry.Foundations.Statements.ProductFormula.Roots
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR
def eH {K : Type} [Field K] (p : ℕ) (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (φ : Cl K) : ℤ :=
  ∑ᶠ (o : PlaceOrbitQuotient H) (_ : o.out ≠ ⊤), dg p H o.out * (epsilon (IsOrderOfDifferential H φ o.out) + if below o.out ∈ Z then 1 else 0)
def X1 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (V : B.HPlace ka K) t (H : Subgroup (GK K)) Z (χ : GK K → PadicAlgClosure₃ l), B.IsUnif V t → IsOpenGaloisSubgroup₂ H → Z.Finite → IsOpenKernelRepresentation H (InertiaOff₂ Z ∪ WildInertiaOver p Z) (o1 χ) →
  ∃ B B', TraceSumsEqPowerSumDifference p H Z (o1 χ) B B' ∧ (B.card : ℤ) - B'.card = eH p H Z (algebraMap K _ t)
def X2 : Prop := ∀ (l p : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K], IsFunctionFieldCharPrimeToEll l p ka K → ∀ (V : B.HPlace ka K) t (H H' : Subgroup (GK K)) Z, B.IsUnif V t → IsOpenGaloisSubgroup₂ H' → H' ≤ H → Z.Finite → H.carrier ∩ (InertiaOff₂ Z ∪ WildInertiaOver p Z) ⊆ H' →
  eH p H' Z (algebraMap K _ t) = H'.relIndex H * eH p H Z (algebraMap K _ t) ∧ ∀ (χ : GK K → PadicAlgClosure₃ l) n, IsOpenKernelRepresentation H' (InertiaOff₂ Z) (o1 χ) → 1 ≤ n → sn p H Z (iy H χ H') n = sn p H' Z χ n
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
