import Functoriality.SmallRank.Statements.CompatibleSystemsCM.NonInducedModularity
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Functoriality.SmallRank.Statements.CMFields.CrystallineFontaineMazur
import Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.PotentialModularityLemmas
import Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.PowerSums
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial
open EllipticTateModule (SplC ez um md zO normOfPlaceUnder IsQuadraticExtensionFld)
open TotallyRealModularity.G (CrystallineSystemMemberOddWeight repOverIntegralClosure)
noncomputable section
namespace DerivedPatching.K
structure Dat (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ) : Prop where
  cm : ModularityOverCMFields.IsCMNumberField₃ k
  fM : FiniteDimensional ℚ M
  fN : FiniteDimensional ℚ N
  int : ∀ P, IsIntegral ℤ (a P)
  pure : ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ (a P) * α + (normOfPlaceUnder k P : ℂ) = 0 →
    ‖α‖ = √(normOfPlaceUnder k P)
  mem : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b < l → SplC l N → ∃ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ
def MemberResiduallyReducible (k M : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) : Prop :=
  ∃ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ ∧ ∃ X : GL (Fin 2) (kl l), ∀ g ∈ Gal k, (X * red (repOverIntegralClosure ρ) g * X⁻¹).val 1 0 = 0
structure IsAlgebraicFrobeniusRootCharacter (k M : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (Φ : Finset (k →+* Qb))
    (μ : WeilDeligneTheory.IdeleGroup₄ k →* Qbˣ) : Prop where
  opn : ∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ k), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ k)) ∧ ∀ u ∈ U, μ u = 1
  principalValue : ∀ x : kˣ, (μ (WeilDeligneTheory.principalIdele₄ k x) : Qb) = ∏ τ ∈ Φ, (τ x)⁻¹
  good : ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 k)), P.IsMaximal → P.under (𝓞 k) = v.asIdeal → Off B P →
    ∀ b : (v.adicCompletion k)ˣ, (Valued.v (b : v.adicCompletion k) = 1 → μ (WeilDeligneTheory.R.atF v b) = 1) ∧
      (Valued.v (b : v.adicCompletion k) = WithZero.exp (-1 : ℤ) →
        (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ ^ 2 - (a P : Qb) * (μ (WeilDeligneTheory.R.atF v b) : Qb)⁻¹ + normOfPlaceUnder k P = 0)
def FullOrReducibleImageDichotomy : Prop := ∀ (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Dat k M N a B b →
  (¬ ∃ K, IsQuadraticExtensionFld k K ∧ ∃ B' : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B' P → ¬ loc k P ≤ Gal K → a P = 0) →
  ∃ b' : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b' < l → SplC l k → ∀ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal k, md ρ g = s) ∨ MemberResiduallyReducible k M a B l lam
def MuS : Prop := ∀ (k M N : Fld) [NumberField k] (a : Ideal Zb → M) (B : Finset ℕ) (b c : ℕ), Dat k M N a B b →
  (∀ b' : ℕ, ∃ (l : ℕ) (_ : Fact l.Prime) (lam : M →+* ℚ_[l]), b' < l ∧ SplC l k ∧
    (∀ p ∈ B, p.Prime → ¬ p ^ c ∣ l - 1) ∧ MemberResiduallyReducible k M a B l lam) → ∃ B' Φ μ, IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ
def AlgebraicCharacterGivesHeckePair : Prop := ∀ (k M N : Fld) [NumberField k] [IsCMField k] (a : Ideal Zb → M) (B B' : Finset ℕ) (b : ℕ) Φ μ,
  Dat k M N a B b → IsAlgebraicFrobeniusRootCharacter k M a B' Φ μ → ∀ σ : M →+* ℂ, CompatibleSystemModularity.CharsFor k fun P => σ (a P)
def PurityGivesGenericity : Prop := ∀ (k M N : Fld) (a : Ideal Zb → M) (B : Finset ℕ) (b : ℕ), Dat k M N a B b →
  ∃ b' : ℕ, ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]), b' < l → ∀ ρ, CrystallineSystemMemberOddWeight 1 k M a B lam ρ →
    ModularityOverCMFields.WithoutGenericity.Generic k (AutomorphyLifting.LiftingStatements.red (repOverIntegralClosure ρ))
def SysOf : Prop := ModularityOverCMFields.WithoutGenericity.FontaineMazurOfRamanujanBound → FullOrReducibleImageDichotomy → MuS → AlgebraicCharacterGivesHeckePair → PurityGivesGenericity → CompatibleSystemModularity.RankTwoCompatibleSystemModularityCM
end DerivedPatching.K
end
end
