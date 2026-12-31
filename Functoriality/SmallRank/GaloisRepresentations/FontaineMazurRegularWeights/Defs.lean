import Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DworkFamily
def IsRegularHodgeTate {p : ℕ} [Fact p.Prime] (n : ℕ) (μ : HodgeTateWeightFamily p) : Prop := ∀ j, (μ j).Nodup ∧ (μ j).card = n
def InfMu {p : ℕ} [Fact p.Prime] {F : Fld} [NumberField F] {n : ℕ} (ι : Ql p ≃+* ℂ) (μ : HodgeTateWeightFamily p)
    (π : Cusp F (Fin n)) : Prop :=
  ∀ j : Qb →+* Ql p, π.inf (PolarisedDeformation.rsC F (ι.toRingHom.comp j)) = (μ j).map fun a : ℤ => ((n : ℂ) - 1) / 2 - (a : ℂ)
end DworkFamily
