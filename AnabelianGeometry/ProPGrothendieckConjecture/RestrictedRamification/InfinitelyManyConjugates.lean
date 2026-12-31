import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.TransferStatements
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.WeightVectors

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise
def ST : Prop := AA fun p m _ K M _ _ _ _ _ _ _ => ∀ x : Ideal (𝓞 M), IsPlaceOver₃ m x → ((p : 𝓞 M) ∉ x ∨ ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (E →+* M) ∧ NumberFieldCase₂.P3 p E) → IsPlaceWithInfiniteOrbit m K x
def ForallUnramifiedSubfields (T : ∀ (p _ : ℕ) [Fact p.Prime] (K N : Type) [Field K] [Field N] [Algebra K N], IntermediateField K N → Prop) : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (K N : Type) [Field K] [NumberField K] [Field N] [Algebra K N] [IsAlgClosure K N], p ≠ 2 → p ∣ m → m ≠ 0 →
    ∀ M ∈ ({NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥, NumberFieldCase₂.SolublePart (NumberFieldCase₂.MaxUnramifiedOutside {v | (m : 𝓞 K) ∈ v} ⊥)} : Set (IntermediateField K N)), T p m K N M
def MaximalUnramifiedClosed : Prop := ForallUnramifiedSubfields fun p m _ K N _ _ _ M => IsGalois K M ∧ IsUnramifiedOutsideWithRoot p m K M N ∧ (NumberFieldCase₂.SolubleExtensionThreePlaces p → ∃ (E : Type) (_ : Field E) (_ : NumberField E), IsGalois ℚ E ∧ Nonempty (E →+* M) ∧ NumberFieldCase₂.P3 p E)
end ProPGrothendieck.RestrictedRamification
