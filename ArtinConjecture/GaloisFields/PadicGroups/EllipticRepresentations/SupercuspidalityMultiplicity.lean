import ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.EllipticPrimeRank
open LocalCorrespondence LocalCorrespondence.LF
def EllipticSupercuspidalAllRanks : Prop := ∀ n : ℕ, 1 ≤ n → ∀ (x : LocalCorrespondence.LF) (e : ℕ) (σ : Irr x n), Ell e σ → σ.SC
end ArtinGalois.EllipticPrimeRank
