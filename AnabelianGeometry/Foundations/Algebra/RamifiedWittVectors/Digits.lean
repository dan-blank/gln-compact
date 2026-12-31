import Mathlib
import AnabelianGeometry.Foundations.Valuations.OrderBounds.AtPoint

namespace PadicSections.G.RamifiedWittVectors

noncomputable section

open PadicSections.G.OrderBoundAtPoint TensorProduct

variable (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ)
def Eis : Prop := E.Monic ∧ 1 ≤ E.natDegree ∧ E.IsEisensteinAt (Ideal.span {(p : ℤ)})
abbrev RamifiedWittVector (k : Type) [CommRing k] : Type := WittVector p k ⊗[ℤ] AdjoinRoot E
def pw (k : Type) [CommRing k] : RamifiedWittVector p E k := (1 : WittVector p k) ⊗ₜ[ℤ] AdjoinRoot.root E
def tc {k : Type} [CommRing k] (a : k) : RamifiedWittVector p E k := WittVector.teichmuller p a ⊗ₜ[ℤ] (1 : AdjoinRoot E)
def wm {k k' : Type} [CommRing k] [CommRing k'] (f : k →+* k') : RamifiedWittVector p E k →+* RamifiedWittVector p E k' :=
  (Algebra.TensorProduct.map (WittVector.map (p := p) f).toIntAlgHom (AlgHom.id ℤ (AdjoinRoot E))).toRingHom
def fr (k : Type) [CommRing k] [CharP k p] (a : ℕ) : RamifiedWittVector p E k →+* RamifiedWittVector p E k := wm p E (iterateFrobenius k p a)
variable {Ω : Type} [Field Ω] [CharP Ω p]
def TeichmullerGeneratedSubring (F : Subfield Ω) (y : Ω) : Subring (RamifiedWittVector p E Ω) := ⨅ n : ℕ, Subring.closure
  ({pw p E Ω, tc p E y} ∪ {x | ∃ a ∈ F, x = tc p E a ^ p ^ n} ∪ {x | pw p E Ω ^ (n + 1) ∣ x})
def IsPBasis₂ (F : Subfield Ω) (y : Ω) : Prop := y ∈ F ∧ ∀ x ∈ F, ∃! c : Fin p → F, x = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ)
def IsWittFrame (F : Subfield Ω) (y : Ω) (a : ℕ) (A : FrobeniusPsiRing) (ι : A.Γ →+* RamifiedWittVector p E Ω) : Prop := A.IsAdmissibleFrobeniusRing ∧ A.p = p ∧ A.Q = p ^ a ∧ Function.Injective ι ∧
  ι.range = TeichmullerGeneratedSubring p E F y ∧ ι A.π = pw p E Ω ∧ ι A.y = tc p E y ∧ ∀ x, ι (A.φ x) = fr p E Ω a (ι x)
def DigitsInValuationSubring {A : FrobeniusPsiRing} (ι : A.Γ →+* RamifiedWittVector p E Ω) (w : ValuationSubring Ω) : Subring A.Γ := (wm p E w.subtype).range.comap ι
def IsIntegralPBasis (F : Subfield Ω) (y : Ω) (w : ValuationSubring Ω) : Prop :=
  y ∈ w ∧ ∀ x ∈ F, x ∈ w → ∃ c : Fin p → F, (∀ i, ((c i : F) : Ω) ∈ w) ∧ x = ∑ i, ((c i : F) : Ω) ^ p * y ^ (i : ℕ)
def IsUniformiserOfSubfield (F : Subfield Ω) (w : ValuationSubring Ω) (t : Ω) : Prop :=
  t ∈ F ∧ t ≠ 0 ∧ w.valuation t < 1 ∧ ∀ x ∈ F, x ≠ 0 → ∃ m : ℤ, w.valuation x = w.valuation t ^ m
def ForallCharPRingAndPolynomial (P : ∀ (p : ℕ) [Fact p.Prime] (_ : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p], Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Polynomial ℤ) (k : Type) [CommRing k] [CharP k p] [PerfectRing k p], Eis p E → P p E k
def W1 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => (∀ x, pw p E k * x = 0 → x = 0) ∧ IsAdicComplete (Ideal.span {pw p E k}) (RamifiedWittVector p E k) ∧
  (∀ x, ∃! a : k, pw p E k ∣ x - tc p E a) ∧ (∀ a b : k, pw p E k ∣ tc p E (a + b) - tc p E a - tc p E b) ∧
  ∃ u : (RamifiedWittVector p E k)ˣ, (p : RamifiedWittVector p E k) = u * pw p E k ^ E.natDegree
def W2 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => ∀ (k₀ : Type) [CommRing k₀] [CharP k₀ p] [PerfectRing k₀ p] (f : k₀ →+* k), Function.Injective f →
  Function.Injective (wm p E f) ∧ (∀ x, pw p E k * x ∈ (wm p E f).range → x ∈ (wm p E f).range) ∧
  (∀ x, (∀ n : ℕ, ∃ z, pw p E k ^ n ∣ x - wm p E f z) → x ∈ (wm p E f).range) ∧
  ∀ T : Set (k →+* k), (∀ c, (∀ s ∈ T, s c = c) → c ∈ f.range) → ∀ x, (∀ s ∈ T, wm p E s x = x) → x ∈ (wm p E f).range
def W3 : Prop := ForallCharPRingAndPolynomial fun p _ E k _ _ => ∀ a : ℕ, 1 ≤ a → (∀ b : kˣ, ∃ c : kˣ, c ^ (p ^ a - 1) * b = 1) → (∀ c : k, ∃ x : k, x ^ p ^ a - x = c) →
  ∀ b : (RamifiedWittVector p E k)ˣ, ∃ α : (RamifiedWittVector p E k)ˣ, fr p E k a α * b = α
end

end PadicSections.G.RamifiedWittVectors
