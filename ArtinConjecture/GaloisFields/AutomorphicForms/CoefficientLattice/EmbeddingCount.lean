import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.EmbeddingsAndPlaces
set_option autoImplicit false
open NumberField IsDedekindDomain AutomorphyLiftingStatement
noncomputable section
namespace ArtinGaloisProofs.CoefficientPlaceEmbedding

section count
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Field E] [NumberField E]

theorem lt_exp_neg_one {a : WithZero (Multiplicative ℤ)} (ha : a < WithZero.exp (-1)) :
    a ≤ WithZero.exp (-2) := by
  rcases eq_or_ne a 0 with rfl | h0
  · exact zero_le
  rw [← WithZero.exp_log h0, WithZero.exp_le_exp]
  rw [← WithZero.exp_log h0, WithZero.exp_lt_exp] at ha
  omega

end count

end ArtinGaloisProofs.CoefficientPlaceEmbedding
