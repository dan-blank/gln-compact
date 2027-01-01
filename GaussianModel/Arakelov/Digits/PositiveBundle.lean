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

variable {V : ℕ+ → Type} {E : ∀ n, S.𝒜.Sub (V n)}

end Arakelov.Digit.Setup
