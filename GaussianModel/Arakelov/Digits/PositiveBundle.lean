import GaussianModel.Arakelov.Digits.VanishingSections

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit.Setup
open Finset Filter Matrix RamanujanBound RamanujanBound.Variety
variable {k I : Type} [CommRing k] {d : ℕ} {X : Variety k} [e : Standard X] [base : Base X d] {S : Setup d X} {a b : X.G} {t : ℕ} {n : I → ℕ+}

section
variable {V : Type} {K : S.𝒜.Sub V}

variable (t a b K) in
def both : Submodule k (V → (X.prod X).A) :=
  (.pi .univ fun _ => (X.prod X).deg (a, b) ⊓ (diagonal X ^ t).restrictScalars k) ⊓ ⨅ φ, (sec K a).comap ((second φ).compLeft V)

attribute [irreducible] both

end

section
variable {V : I → Type} {K : ∀ i, S.𝒜.Sub (V i)}

variable (t n K) in
def pairs (g : X.G × X.G) : AddSubgroup (∀ i, V i → (X.prod X).A) :=
  ⟨⟨⟨{f | Digits₁ (n ·) f ∧ ∀ i, f i ∈ both ((n i : ℕ) • g.1) ((n i : ℕ) • g.2) (t * n i) (K i)}, fun a b => ⟨a.1.add b.1, fun i => add_mem (a.2 i) (b.2 i)⟩⟩,
    .zero, fun _ => zero_mem _⟩, fun a => ⟨.of fun _ _ => (a.1.seq ..).neg, fun i => neg_mem (a.2 i)⟩⟩

variable [∀ i, Fintype (V i)] [CardHasFewDigits (n ·) V]

end

variable {V : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)}

end Arakelov.Digit.Setup
