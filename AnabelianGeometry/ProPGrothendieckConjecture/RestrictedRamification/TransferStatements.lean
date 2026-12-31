import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.Defs

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
section
variable (p : ℕ) [Fact p.Prime] {G X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousConstSMul G Y]
abbrev PadicMeasures (Y : Type) [TopologicalSpace Y] := C(Y, ℚ_[p]) →L[ℚ_[p]] ℚ_[p]
variable {p} (δ : G → PadicMeasures p Y)
variable (p) (W : Subgroup G) (S : Set X)
variable {p} (P : ∀ (V : Subgroup G) (j : ℕ), Set (V →* Multiplicative (ZMod (p ^ j))))
end
def ForallNumberFieldExtensions (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N], Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 → (∃ ζ : K, IsPrimitiveRoot ζ p) → T p m K N
section
variable (m : ℕ) {K A : Type} [Field K] [NumberField K] [CommGroup A] (d : Ideal (𝓞 K) → A)
def IsPrimeToPart (ν : 𝓞 K) (I : Ideal (𝓞 K)) : Prop := IsNonzeroCoprimeIdeal m I ∧ ∃ J n, Ideal.span {ν} = I * J ∧ (m : 𝓞 K) ^ n ∈ J
def ComponentsTrivialAt (T : Set (Ideal (𝓞 K))) : Prop := ∃ r, ∀ ν I, IsPrimeToPart m ν I → (∀ v ∉ T, IsPlaceOver₃ m v → ν - 1 ∈ v ^ r) → om d I = 1
end
def ReciprocityModPrimePower (p m j : ℕ) (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] : Prop := ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d →
  ComponentsTrivialAt m d {v | ∀ w : Ideal (𝓞 N), w.IsMaximal → w.comap (algebraMap _ _) = v → stabilizer _ w ≤ ψ.ker}
def Lc (p m j : ℕ) (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] : Prop := ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d (w : Ideal (𝓞 N)), Fd m ψ d → IsPlaceOver₃ m w → ComponentsTrivialAt m d {w.comap (algebraMap _ _)} → stabilizer _ w ≤ ψ.ker
def ReciprocityAllExponents : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j, ReciprocityModPrimePower p m j K N
def L1 : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => Lc p m 1 K N
def LocalCompatibilityAllPowers : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ j, Lc p m j K N
def LocalPowersAndCharacters : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => ∀ w : Ideal (𝓞 N), IsPlaceOver₃ m w → ∀ v, v = w.comap (algebraMap (𝓞 K) _) → (∀ j, ∃ r, ∀ ν : 𝓞 K, ν - 1 ∈ v ^ r → ∃ y : N, y ^ p ^ j = algebraMap K N ν ∧ ∀ g : N ≃ₐ[K] N, g • w = w → g y = y) ∧
  (ContinuousCharactersModN p (stabilizer (N ≃ₐ[K] N) w)).encard = p ^ 2 * Nat.card (𝓞 K ⧸ (Ideal.span {(p : 𝓞 K)} ⊔ v ^ Module.finrank ℚ K)) ∧ ∀ φ ∈ ContinuousCharactersModN p (stabilizer (N ≃ₐ[K] N) w), ∃ ψ ∈ ContinuousCharactersModN p (N ≃ₐ[K] N), ∀ g, φ g = ψ g
def IdealsRepresentElements : Prop := ForallNumberFieldExtensions fun p m _ K N _ _ _ _ => (∀ j (g : N ≃ₐ[K] N), ∃ I, IsNonzeroCoprimeIdeal m I ∧ ∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d → om d I = ψ g) ∧ ∀ s, ∀ᶠ j in Filter.atTop, ∀ I I', IsNonzeroCoprimeIdeal m I → IsNonzeroCoprimeIdeal m I' →
  (∀ ψ ∈ ContinuousCharactersModN (p ^ j) (N ≃ₐ[K] N), ∀ d, Fd m ψ d → om d I = om d I') → ∃ (t : ℕ) (a a' : 𝓞 K), ¬ p ∣ t ∧ (m : 𝓞 K) ^ s ∣ a - 1 ∧ (m : 𝓞 K) ^ s ∣ a' - 1 ∧ a ≠ 0 ∧ I ^ t * Ideal.span {a} = I' ^ t * Ideal.span {a'}
end ProPGrothendieck.RestrictedRamification
