import ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import ArtinConjecture.AllFields.EveryField.RankInduction.Representability
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.DerivationTangentSolutions
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA TrivSqZeroExt IsLocalRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {E : ImagQuad p} {F : Fld E} {n : ℕ} {S : F.Lev}
  {B : Type} [CommRing B] [Algebra O B]

theorem isCNL_quotient_of_isPrime_of_sols_le : ∀ 𝔭 : Ideal (𝒰 O F n), 𝔭.IsPrime → sols O n S ≤ 𝔭 → IsCNL (𝒰 O F n ⧸ 𝔭) := by
  intro 𝔭 h𝔭 hle
  have : Nontrivial (𝒰 O F n ⧸ 𝔭) := Ideal.Quotient.nontrivial_iff.2 h𝔭.ne_top
  exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)

end ArtinAllFieldsProofs.DerivationTangentSolutions
