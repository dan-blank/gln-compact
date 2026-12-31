import PadicHodgeTheory.DeRham.TateSen.IntervalConditions
import PadicHodgeTheory.DeRham.LocallyAnalytic.Actions
import PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors

noncomputable section

namespace DeRhamLocal

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_taylor (n : ℕ) : ∃ (c : ℕ → ExtendedRobbaField p → ExtendedRobbaField p) (C δ : ℝ) (S : Finset (PadicAlgClIntegers₃ p)), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
    (∀ i, ∀ a ∈ CyclotomicLayerField₂ p (n + 1), ‖c i a‖ ≤ C ^ i * ‖a‖) ∧
    (∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => cyclotomicCharSubOne g ^ i • c i a) (g • a)) ∧
    ∀ e : Isom p, e.Fixes S → ∀ X : ExtendedRobbaField p, ‖X‖ ≤ δ → robbaMap e (res p (tI p)) = (1 + X) * res p (tI p) →
      ∀ a ∈ CyclotomicLayerField₂ p (n + 1), HasSum (fun i => X ^ i * c i a) (robbaMap e a) := ExpansionAux.taylor n

variable {d : Type} [Fintype d] [DecidableEq d]

end DeRhamLocal
