import AnabelianGeometry.Foundations.NumberFields.Cyclotomic.BernoulliDigits
import AnabelianGeometry.Foundations.GroupTheory.SL2.CongruenceSubgroup
import AnabelianGeometry.Foundations.NumberFields.Cyclotomic.UnitReduction

noncomputable section

namespace PadicSections
namespace G
namespace SL2FunctionAction

open PadicSections.G.BernoulliDigitMixedDifference PadicSections.G.SL2CongruenceUnipotents Matrix

abbrev IntegersAwayFrom (l : ℕ) : Type := Localization.Away (l : ℤ)
abbrev SL2 (A : Type) [CommRing A] : Type := Matrix.SpecialLinearGroup (Fin 2) A
def ac {A R : Type} [CommRing A] (g : SL2 A) (Φ : (Fin 2 → A) → R) : (Fin 2 → A) → R := fun v => Φ (Matrix.vecMul v g.1)
def IsPeriodicSupportedOnLattice {A R : Type} [CommRing A] [Zero R] (s : A) (N : ℕ) (Φ : (Fin 2 → A) → R) : Prop := (∀ v, Φ v ≠ 0 → ∀ i, ∃ z : ℤ, v i = (z : A) * s) ∧
  (∀ (v : Fin 2 → A) (z : Fin 2 → ℤ), Φ (v + fun i => (z i : A) * (N : A) * s) = Φ v) ∧ Φ 0 = 0
def b1 (N a : ℕ) : ℤ := if a = 0 then 0 else 2 * (a : ℤ) - (N : ℤ)
def b2 (N a : ℕ) : ℤ := 6 * (a : ℤ) ^ 2 - 6 * (a : ℤ) * (N : ℤ) + (N : ℤ) ^ 2
def sm {A R : Type} [CommRing A] [CommRing R] (s : A) (N : ℕ) (Φ : (Fin 2 → A) → R) (b : ℕ → ℕ → ℤ) : R :=
  ∑ x : Fin N, ∑ y : Fin N, Φ ![((x : ℕ) : A) * s, ((y : ℕ) : A) * s] * ((b x y : ℤ) : R)
def Coc {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (𝓛 : Set (A × ℕ)) (C : SL2 A → ((Fin 2 → A) → R) → R) : Prop :=
  ∀ q ∈ 𝓛, ∀ Φ : (Fin 2 → A) → R, IsPeriodicSupportedOnLattice q.1 q.2 Φ → ∀ g : SL2 A, (∀ Φ', IsPeriodicSupportedOnLattice q.1 q.2 Φ' → C g (Φ + Φ') = C g Φ + C g Φ') ∧
    (∀ ρ : R, C g (ρ • Φ) = ρ * C g Φ) ∧ (∀ g' : SL2 A, C (g' * g) Φ = C g' (ac g Φ) + C g Φ) ∧
    (∀ t : A, g.1 = !![1, t; 0, 1] → (12 : R) * (q.2 : R) ^ 2 * C g Φ = ι t * sm q.1 q.2 Φ fun x _ => b2 q.2 x) ∧
    (g.1 = !![0, -1; 1, 0] → (4 : R) * (q.2 : R) ^ 2 * C g Φ = sm q.1 q.2 Φ fun x y => b1 q.2 x * b1 q.2 y) ∧
    ∀ (c : ℕ) (Φ' : (Fin 2 → A) → R), 1 ≤ c → (∀ v, Φ' v = Φ fun i => (c : A) * v i) → (∀ v, Φ v ≠ 0 → ∀ i, (c : A) ∣ v i) →
      (∃ q' ∈ 𝓛, IsPeriodicSupportedOnLattice q'.1 q'.2 Φ') → C g Φ' = C g Φ
def li (l : ℕ) : IntegersAwayFrom l := IsLocalization.Away.invSelf (l : ℤ)
def LevelPairSet (l p : ℕ) : Set (IntegersAwayFrom l × ℕ) := {q | ∃ k : ℕ, q = (li l ^ k, p * l ^ (2 * k))}
def Gen : Prop := ∀ l : ℕ, l.Prime → elem (IntegersAwayFrom l) ⊤ = ⊤
def S1 : Prop := ∀ (l p : ℕ) (R : Type) [CommRing R] (ι : IntegersAwayFrom l →+* R), l.Prime → p.Prime → p ≠ l → IsUnit ((6 * p : ℕ) : R) → ∃ C, Coc ι (LevelPairSet l p) C
def IsHomogeneousLevelFunction {R : Type} [CommRing R] (l p : ℕ) (f : (Fin 2 → IntegersAwayFrom l) → R) : Prop :=
  (∃ k : ℕ, IsPeriodicSupportedOnLattice (li l ^ k) (l ^ (2 * k)) f) ∧ ∀ v, (p : R) * f (fun i => (p : IntegersAwayFrom l) * v i) = f v
def IsAdditiveOnLevelFunctions {R : Type} [CommRing R] (l p : ℕ) (la : ((Fin 2 → IntegersAwayFrom l) → R) → AddCircle (1 : ℚ)) : Prop :=
  ∀ f f', IsHomogeneousLevelFunction l p f → IsHomogeneousLevelFunction l p f' → la (f + f') = la f + la f'
def HS (P : ∀ (l p : ℕ) [Fact l.Prime] [Fact p.Prime] (R : Type) [CommRing R] (_ : IntegersAwayFrom l →+* ZMod p)
    (_ : SL2 (IntegersAwayFrom l) → ((Fin 2 → IntegersAwayFrom l) → R) → R), Prop) : Prop := ∀ (l p K : ℕ) [Fact l.Prime] [Fact p.Prime] (R : Type) [CommRing R]
  (ι : IntegersAwayFrom l →+* R) (red : IntegersAwayFrom l →+* ZMod p) C, p ≠ l → IsUnit ((6 * p * (l - 1) * (p ^ 2 - 1) : ℕ) : R) → (p : R) ^ ((l - 1) * l ^ K) = 1 →
  Coc ι (LevelPairSet l p) C → P l p R red C
def S3 : Prop := HS fun l p _ _ R _ _ _ => ∀ (q : Ideal (IntegersAwayFrom l)) (la : ((Fin 2 → IntegersAwayFrom l) → R) → AddCircle (1 : ℚ)), q ≠ ⊥ → IsAdditiveOnLevelFunctions l p la → (∀ g ∈ unip (IntegersAwayFrom l) q, ∀ f, IsHomogeneousLevelFunction l p f → la (ac g f) = la f) →
  ∀ f, IsHomogeneousLevelFunction l p f → la f = 0
end SL2FunctionAction
end G
end PadicSections

end
