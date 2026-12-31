import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.BigResidualImageStatement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.SolubleTowers
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily.F.QuadraticStepLemmas
open PolarisedDeformation DworkFamily DworkFamily.GaloisDataAscent

lemma hom_red {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} (h : IsRep H R) :
    IsHom H (red R) := fun a ha b hb => by
  simp only [red, h.1 a ha b hb, map_mul]

lemma isRep_tw_inv {l n : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep n (Ol l)} {ψ : G → (Ol l)ˣ}
    (h : IsRep H R) (c : IsRep H (c1 ψ)) : IsRep H (TensorProductLifting.tw R fun g => (ψ g)⁻¹) :=
  AutomorphicRepresentationsGL.rep_tw h (WeilDeligneTheory.A.isWeilCharacter_inv (TensorProductLifting.isRep_diagonalCharacters_iff.1 c 0))

end DworkFamily.F.QuadraticStepLemmas

end
end
