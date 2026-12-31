import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.Characters.WeilPairingCharacters
import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

variable (q : ℕ)

def LangSemilinearFixedSpan : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharP k q], q.Prime →
    ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (s : ℕ), 0 < s →
    ∀ φ : V →+ V, Function.Bijective φ → (∀ (c : k) (v : V), φ (c • v) = c ^ (q ^ s) • φ v) →
      ∃ (n : ℕ) (b : Module.Basis (Fin n) k V), ∀ i, φ (b i) = b i

def FixedLinesCountCastEqOne : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ (m : FrobeniusModel q k F) (D : HDiv k F),
      HDiv.push m.pi D - D ∈ Prin k F → LSp D ≠ ⊥ →
      {E : HDiv k F | m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F}.Finite ∧
      ((Nat.card {E : HDiv k F // m.IsRat E ∧ (∀ V, 0 ≤ E V) ∧ E - D ∈ Prin k F} : ℕ) : k) = 1

def FrobeniusFixedPlacesFinite₃ : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [CharP k q] [Field F] [Algebra k F],
    q.Prime → (∀ x : k, ∃ n : ℕ, 0 < n ∧ x ^ (q ^ n) = x) → IsFunField k F →
    ∀ (m : FrobeniusModel q k F) (n : ℕ), 0 < n →
      {V : HPlace k F | HPlace.push (ConstantPreservingAutPowers.pow m.pi n) V = V}.Finite

end O
end PadicSections
