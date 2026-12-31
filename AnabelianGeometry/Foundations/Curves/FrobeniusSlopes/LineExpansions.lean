import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.Model

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open Polynomial

structure LineExpansionData (O k R E : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] where
  (π : O) (p f : ℕ) (r : O →+* k) (τ : k →*₀ O) (t : R) (F : R →ₐ[O] R) (δ : Derivation O R R) (ι : LaurentSeries O →ₐ[O] E) (co : ℤ → (E →ₗ[O] O)) (lb : Option k → (R →ₐ[O] E))
namespace LineExpansionData
variable {O k R E : Type} [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] (Λ : LineExpansionData O k R E)
def IsValidLineExpansion : Prop := Λ.p.Prime ∧ 1 ≤ Λ.f ∧ Irreducible Λ.π ∧ Λ.π ∣ (Λ.p : O) ∧ Λ.r Λ.π = 0 ∧ (∀ c, Λ.r (Λ.τ c) = c) ∧ Irreducible (algebraMap O R Λ.π) ∧ IsAdicComplete (Ideal.span {Λ.π}) R ∧
  (∀ P : O[X], algebraMap O R Λ.π ∣ aeval Λ.t P → C Λ.π ∣ P) ∧ (∀ x, ∃ P Q : O[X], ¬ C Λ.π ∣ Q ∧ algebraMap O R Λ.π ∣ x * aeval Λ.t Q - aeval Λ.t P) ∧ Λ.F Λ.t = Λ.t ^ Λ.p ^ Λ.f ∧ Λ.δ Λ.t = 1 ∧
  IsAdicComplete (Ideal.span {Λ.π}) E ∧ (∀ n x, Λ.co n (Λ.ι x) = x.coeff n) ∧ (∀ y, ∃ x, algebraMap O E Λ.π ∣ y - Λ.ι x) ∧ (∀ y (j : ℕ), (∀ n, Λ.π ^ j ∣ Λ.co n y) → algebraMap O E Λ.π ^ j ∣ y) ∧
  (∀ b, Λ.lb (some b) Λ.t = Λ.ι (HahnSeries.C (Λ.τ b) + HahnSeries.single 1 1)) ∧ Λ.lb none Λ.t = Λ.ι (HahnSeries.single (-1) 1)
def HasPoleBoundModPower (c d : ℕ) (y : E) : Prop := ∀ (m : ℕ) (n : ℤ), n < -((d + c * m : ℕ) : ℤ) → Λ.π ^ m ∣ Λ.co n y
def HasPoleBoundsOnLine (β : Finset k) (c d : ℕ) (x : R) : Prop := Λ.HasPoleBoundModPower c d (Λ.lb none x) ∧ ∀ b, if b ∈ β then Λ.HasPoleBoundModPower c d (Λ.lb (some b) x) else Λ.HasPoleBoundModPower 0 0 (Λ.lb (some b) x)
end LineExpansionData
def ForallLineExpansionData (P : ∀ (O k R E : Type) [CommRing O] [Field k] [CommRing R] [Algebra O R] [CommRing E] [Algebra O E] (_ : LineExpansionData O k R E), Prop) : Prop := ∀ (O k R E : Type) [CommRing O] [IsDomain O] [CharZero O]
  [IsDiscreteValuationRing O] [Field k] [IsAlgClosed k] [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra O R] [CommRing E] [Algebra O E] (Λ : LineExpansionData O k R E)
  [IsAdicComplete (Ideal.span {Λ.π}) O], Λ.IsValidLineExpansion → P O k R E Λ
end FrobeniusSlopes
end G
end PadicSections
