import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.GaloisHypotheses
import Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses
import Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FlagStatement
import Functoriality.SmallRank.GroupTheory.ResidualImage.AdjointStatement
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.SteinbergStatement

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World AlgebraicGeometry IsLocalRing

namespace GaloisComparison

def Kummer : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (P : Ideal Zb), FiniteDimensional ℚ k → P.IsMaximal →
    (l : Zb) ∉ P → ∃ κ : G → ℚ_[l], ContinuousOn κ (loc k P) ∧ (∀ g, ‖κ g‖ ≤ 1) ∧
      (∀ g ∈ loc k P, ∀ h ∈ loc k P, κ (g * h) =
        κ g + ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) * κ h) ∧
      ∃ σ ∈ Ine P ⊓ Gal k, κ σ ≠ 0

variable {m : ℕ} (W : World m)

noncomputable def qq (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))

structure NumberTheoryFacts : Prop where
  cheb : Chebotarev
  a21 : ExtensionWithPrescribedCompletions
  pt : PoitouTate
  chebDen : ChebDen
  classCheb : ClassCheb
  hermite : Hermite
  kummer : Kummer
  brauer : SymmetricPowerDeduction.Brauer

end GaloisComparison
