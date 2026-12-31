import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.LimitSections.UnramifiedLimit

open Matrix

namespace PadicSections
namespace B

section L6I
variable {q : ℕ} [Fact q.Prime] {h : ℕ}

noncomputable def PadicIntToPadicComplex₇ : ℤ_[q] →+* ℂ_[q] :=
  (algebraMap ℚ_[q] ℂ_[q]).comp PadicInt.Coe.ringHom

noncomputable def L6_ev (a : ℕ → (Fin h → ℂ_[q])) (t : ℂ_[q]) : Fin h → ℂ_[q] :=
  ∑' n, t ^ n • a n

def L6_Tate (e0 : Fin h → ℂ_[q]) (ε : ℝ) (f : (Fin h → ℂ_[q]) → ℂ_[q]) : Prop :=
  ∃ c : (Fin h →₀ ℕ) → ℂ_[q],
    Filter.Tendsto (fun α => ‖c α‖ * ε ^ (α.sum fun _ n => n)) Filter.cofinite (nhds 0) ∧
    ∀ om : Fin h → ℂ_[q], (∀ k, ‖om k - e0 k‖ ≤ ε) →
      HasSum (fun α => c α * ∏ k, (om k - e0 k) ^ α k) (f om)

noncomputable def PadicComplexMatrixExp (M : Matrix (Fin h) (Fin h) ℂ_[q]) : Matrix (Fin h) (Fin h) ℂ_[q] :=
  ∑' k : ℕ, ((k.factorial : ℂ_[q]))⁻¹ • M ^ k

noncomputable def VectorSeriesConjugate (ph : RingAut ℂ_[q]) (k : ℕ) (a : ℕ → (Fin h → ℂ_[q])) : ℕ → (Fin h → ℂ_[q]) :=
  fun n j => (ph ^ k) (a n j)

noncomputable def FormFunctionConjugate (ph : RingAut ℂ_[q]) (k : ℕ) (f : (Fin h → ℂ_[q]) → ℂ_[q]) :
    (Fin h → ℂ_[q]) → ℂ_[q] :=
  fun om => (ph ^ k) (f fun j => (ph ^ k)⁻¹ (om j))

end L6I

def InClosedPolydisc {q : ℕ} [Fact q.Prime] {h : ℕ} (e0 : Fin h → ℤ_[q]) (ε : ℝ) (om : Fin h → ℂ_[q]) :
    Prop :=
  ∀ j, ‖om j - PadicIntToPadicComplex₇ (e0 j)‖ ≤ ε

noncomputable def VectorSeriesDerivative {q : ℕ} [Fact q.Prime] {h : ℕ} (a : ℕ → (Fin h → ℂ_[q])) : ℕ → (Fin h → ℂ_[q]) :=
  fun n => ((n + 1 : ℕ) : ℂ_[q]) • a (n + 1)

noncomputable def FormSeriesDotProduct {q : ℕ} [Fact q.Prime] {h d : ℕ} (u : Fin d → ℕ → (Fin h → ℂ_[q]))
    (z : Fin d → (Fin h → ℂ_[q]) → ℂ_[q]) (i : Fin d) (om : Fin h → ℂ_[q]) : ℂ_[q] :=
  om ⬝ᵥ L6_ev (u i) (z i om)

end B
end PadicSections
