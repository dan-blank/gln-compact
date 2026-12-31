import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace EulerProductAndPowerSums

def Adm {I : Type} (dg : I → ℕ) : Prop := (∀ i, 1 ≤ dg i) ∧ ∀ n : ℕ, {i | dg i = n}.Finite
def EulerProductSeries {I R : Type} [CommRing R] (dg : I → ℕ) (f : I → R) : PowerSeries R :=
  PowerSeries.mk fun n => ∑ᶠ D ∈ {D : I →₀ ℕ | (D.sum fun i m => m * dg i) = n}, D.prod fun i m => f i ^ m
def HasLogDerivativePowerSums {R : Type} [CommRing R] (Λ : PowerSeries R) (s : ℕ → R) : Prop := PowerSeries.constantCoeff Λ = 1 ∧
  PowerSeries.X * PowerSeries.derivativeFun Λ = Λ * PowerSeries.mk fun n => if n = 0 then 0 else s n
def Rst {R : Type} [CommRing R] (π : R) (Λ : PowerSeries R) : Prop := ∀ κ : ℕ, ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → π ^ κ ∣ PowerSeries.coeff n Λ
def ForallFiniteResidueDomain (P : ∀ (p : ℕ) (O : Type) [CommRing O] (_ : O), Prop) : Prop := ∀ (p : ℕ) (O : Type) [CommRing O] [IsDomain O] (π : O), p.Prime →
  (Ideal.span {π}).IsMaximal → Finite (O ⧸ Ideal.span {π}) → IsAdicComplete (Ideal.span {π}) O → π ∣ (p : O) → (p : O) ≠ 0 → P p O π
open Classical in
def H1 : Prop := ForallFiniteResidueDomain fun _ O _ π => ∀ r m : ℕ, ∃ j : ℕ, ∀ a : O, ∃ P : Polynomial O, ∀ x : O, π ^ (j + m) ∣ P.eval x - if π ^ r ∣ x - a then π ^ j else 0
def H4 : Prop := ForallFiniteResidueDomain fun p O _ π => (∃ N : ℕ, 1 ≤ N ∧ ∀ u : Oˣ, IsOfFinOrder u → u ^ N = 1) ∧ (∃ r : ℕ, ∀ u : Oˣ, IsOfFinOrder u → π ^ r ∣ (u : O) - 1 → u = 1) ∧
  ∀ T : Finset Oˣ, (∀ u ∈ T, ¬ IsOfFinOrder u) → ∃ (O' : Type) (_ : CommRing O') (h : O →+* O') (χ : Oˣ →* O'ˣ) (r e : ℕ), IsDomain O' ∧
    Function.Injective h ∧ (∀ x : O', (∀ n : ℕ, h π ^ n ∣ x) → x = 0) ∧ (∀ u : Oˣ, π ^ r ∣ (u : O) - 1 → χ u = 1) ∧ (∀ u, χ u ^ p ^ e = 1) ∧ ∀ u ∈ T, χ u ≠ 1
end EulerProductAndPowerSums
end G
end PadicSections
