import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreTheta.Main
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.Fibre
import AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.Main

open Complex Matrix Polynomial
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
abbrev Φ₃ : Raw BaseSubfield₂ 1 1 := thFam.raw 3
abbrev M2 (S : Type) := Mx 1 S
abbrev Pt := Fin 1 → ℂ
instance instFactPrimeOfNatNat_abelianVarieties : Fact (Nat.Prime 7) := ⟨by norm_num⟩
def tp {S : Type} [CommRing S] {k : ℕ} (a : M2 S) (c : TensorCoordinates₂ 1 k S) : TensorCoordinates₂ 1 k S := slotwiseTensorAction (fun _ => a) c
def W0 {k : ℕ} (c : TensorCoordinates₂ 1 k ℤ) : Prop := ∀ (S : Type) [CommRing S] (a b : S), tp !![a, -b; b, a] (fun s => (c s : S)) = (a ^ 2 + b ^ 2) ^ k • fun s => (c s : S)
def Prim (N : ℕ) (m : Fin 2 → ℤ) : Prop := ¬∀ a, (N : ℤ) ∣ m a
def Ker (N : ℕ) (g : M2 ℤ) (m : Fin 2 → ℤ) : Prop := g.det = N ∧ ∀ a, (N : ℤ) ∣ (g *ᵥ m) a

section
variable {p : ℕ} [Fact p.Prime]
def Gd (x : ℂ_[p]) : Prop := ‖x‖ = 1 ∧ ‖x - 1‖ = 1
variable (j : ℂ →+* ℂ_[p])
end
def Skew (φ : M2 ℂ_[7]) : Prop := ‖φ 0 0‖ = 1 ∧ ‖φ 1 1‖ = 1 ∧ ‖φ 1 0‖ = 1 ∧ ‖φ 0 0 ^ 2 - φ 1 1 ^ 2‖ = 1 ∧ φ 0 1 ≠ 0 ∧ ‖φ 0 1‖ ≤ 7⁻¹
def Stab {F : Type} [Field F] {k : ℕ} (W : Submodule F (TensorCoordinates₂ 1 k F)) (a : M2 F) : Prop := ∀ c ∈ W, tp a c ∈ W
def Has {F : Type} [Field F] {k : ℕ} (W : Submodule F (TensorCoordinates₂ 1 k F)) : Prop := ∃ B : M2 F, B.det ≠ 0 ∧ ∀ c, W0 c → tp B (fun s => (c s : F)) ∈ W
def DensityAtSeven : Prop := ∀ k (W : Submodule ℂ_[7] (TensorCoordinates₂ 1 k ℂ_[7])) (u : ℂ_[7]) φ, Has W → u ≠ 0 → Stab W !![u, 0; 0, -u] → Skew φ → Stab W φ → W = ⊤
def DensityAtThree : Prop := ∀ k (W : Submodule ℚ_[3] (TensorCoordinates₂ 1 k ℚ_[3])), Has W → Stab W !![0, -1; 1, 0] →
  (∀ m, Prim 3 m → ∃ (g : M2 ℤ) (γ : M2 ℤ_[3]), Ker 3 g m ∧ IsUnit γ ∧ Stab W ((γ * g.map ((↑) : ℤ → ℤ_[3])).map ((↑) : ℤ_[3] → ℚ_[3]))) → W = ⊤

end MumfordTateTateForms.LG.Sd
