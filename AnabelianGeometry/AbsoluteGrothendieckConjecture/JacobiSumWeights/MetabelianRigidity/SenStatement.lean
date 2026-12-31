import AnabelianGeometry.AbsoluteGrothendieckConjecture.JacobiSumWeights.MetabelianRigidity.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.RankOne.Statement

namespace AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def shiftedEval (ξ : Fin 2 → ℂ_[p]) (r : padicIntPowerSeriesTwo p) : ℂ_[p] :=
  ∑' k : Fin 2 →₀ ℕ, (rankOneBaseCp p).ι (MvPowerSeries.coeff k r) * (ξ 0 - 1) ^ (k 0) * (ξ 1 - 1) ^ (k 1)

def characterGeneratorValues {F : Type} [Group F] (x y : F) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) : Fin 2 → ℂ_[p] :=
  ![((ψ (toTopSubgroup x) : ℂ_[p]ˣ) : ℂ_[p]), ((ψ (toTopSubgroup y) : ℂ_[p]ˣ) : ℂ_[p])]

def lineFactorCocycleRelation {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (x y : F) (ρ ρ' : H0 →* MulAut F) (μ : H0 → padicIntPowerSeriesTwo p) : Prop :=
  ∀ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ → isOffWalls p x y ψ →
    ∀ φ H c φ' H' c', isCrossedHomLine p ρ ψ φ H c → isCrossedHomLine p ρ' ψ φ' H' c' →
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∃ G0 : Subgroup (padicInertiaSubgroup p), IsOpen (G0 : Set (padicInertiaSubgroup p)) ∧
        G0 ≤ H ⊓ H' ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ G0 →
          ∃ ω : ℂ_[p], (∃ n : ℕ, ω ^ (p ^ n) = 1) ∧
            c σ = ω * shiftedEval p (characterGeneratorValues p x y ψ) (μ σ) ^ e * c' σ

def lineWeightUnique : Prop :=
  ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (x y : F) (ρ : H0 →* MulAut F)
    (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ),
    p ≠ 2 → isMarkedHodgeTateFreeProPAction p H0 F x y ρ → IsPPowerOrderChar p ⊤ ψ → ψ ≠ 1 → ∀ w w' : ℤ,
      HasCohomologyWeights p ρ ⊤ ψ 1 ![w] → HasCohomologyWeights p ρ ⊤ ψ 1 ![w'] → w = w'

end

end AbsoluteGrothendieck.JacobiSumWeightsMetabelianRigidity.B
