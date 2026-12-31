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

structure Expansion (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) where
  D : Submodule ℚ_[p] (Matrix d d (ExtendedRobbaInterval p))
  N : Module.End ℚ_[p] D
  y : D
  Q : Matrix d d (ExtendedRobbaInterval p)
  C : ℝ
  δ : ℝ
  S : Finset (PadicAlgClIntegers₃ p)
  inv : Q * y.1 = 1
  one_le : 1 ≤ C
  pos : 0 < δ
  lt : C * δ < 1
  bound : ∀ v : D, ∃ A : ℝ, ∀ i, ‖(bin p N i v).1‖ ≤ A * C ^ i
  hasSum : ∀ g, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ v : D, HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i v).1) (star ρ g v.1)
  frob_eq : ∀ e : Isom p, e.Fixes S → ∀ X : ExtendedRobbaField p, ‖X‖ ≤ δ → robbaMap e (res p (tI p)) = (1 + X) * res p (tI p) →
    ∃ Φ : Matrix d d (ExtendedRobbaField p), HasSum (fun i => X ^ i • (Q.map (robbaIntervalMap e) * (bin p N i y).1).map (res p)) Φ ∧
      HasSum (fun i => X ^ i • (Q.map (robbaIntervalMap e) * (bin p N i y).1).map (frob p)) Φ

def Expansion.Y {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} (E : Expansion ρ) (i : ℕ) : Matrix d d (ExtendedRobbaInterval p) := (bin p E.N i E.y).1

end DeRhamLocal
