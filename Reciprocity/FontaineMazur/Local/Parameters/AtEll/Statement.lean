import Reciprocity.FontaineMazur.Local.Parameters.AtEll.PeriodRing
import Reciprocity.FontaineMazur.Local.Parameters.Statement

noncomputable section

open PeriodRingTheory NumberField Matrix

namespace FontaineMazurTheory.Local.Parameters

namespace AtEll

variable {ℓ : ℕ} [Fact ℓ.Prime] {n : Type} [Fintype n] (ρ : GalK ℚ_[ℓ] → Matrix n n (PadicAlgCl ℓ))

def weilAction (j : ℕ) (g : GalK ℚ_[ℓ]) : Module.End (PadicAlgCl ℓ) (n → PeriodRing ℓ) :=
  .pi fun a => ∑ b, ρ g a b • (act g * frob ℓ ^ j).toLinearMap ∘ₗ .proj b

variable (ℓ n) in
def monodromy : Module.End (PadicAlgCl ℓ) (n → PeriodRing ℓ) := (der ℓ).compLeft n

def weilDeligne (H : Subgroup (GalK ℚ_[ℓ])) (ι : PeriodRing ℓ → PadicAlgCl ℓ) : Submodule (PadicAlgCl ℓ) (n → PeriodRing ℓ) :=
  .span _ {d | (∀ g ∈ H, weilAction ρ 0 g d = d) ∧ ∀ c, (∀ g ∈ H, act g c = c) → c • d = ι c • d}

end AtEll

end FontaineMazurTheory.Local.Parameters
