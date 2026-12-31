import Reciprocity.FontaineMazur.Local.Parameters.Statement
import Reciprocity.FontaineMazur.Local.HodgeTate.Weights

namespace FontaineMazurTheory.Local.Parameters

def Parameter.MatchesWeights {Ω : Type} [Field Ω] [CharZero Ω] {ℓ r : ℕ} [Fact ℓ.Prime] {𝔔 : ∀ p, PrimeAbove Ω p}
    (ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)) (w : ℕ) (P : Parameter 𝔔) : Prop :=
  ∀ e : Ω →+* PadicAlgCl ℓ, ∃ h, Hodge.HasHodgeTateWeights ρ e h ∧ P.angles = h.map fun a : ℕ => (2 * a - w : ℤ)

end FontaineMazurTheory.Local.Parameters
