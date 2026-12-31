import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def isJointlyContinuousAction (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  Continuous fun q : H0 × F => ρ q.1 q.2

def isContinuousHomToCp {F : Type} [Group F] [TopologicalSpace F] (U : Subgroup F) (φ : U → ℂ_[p]) :
    Prop :=
  Continuous φ ∧ ∀ u v : U, φ (u * v) = φ u + φ v

def actionPreservesSubgroup {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] (ρ : H0 →* MulAut F)
    (H : Subgroup (padicInertiaSubgroup p)) (U : Subgroup F) : Prop :=
  ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : F, ρ σ u ∈ U ↔ u ∈ U

def isCyclotomicEigenHom {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) (U : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (φ : U → ℂ_[p]) :
    Prop :=
  isContinuousHomToCp p U φ ∧ ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → ∀ u : U, ∀ h : ρ σ (u : F) ∈ U,
    φ ⟨ρ σ (u : F), h⟩ =
      (rankOneBaseCp p).ι ((inertiaCyclotomicChar p (σ : padicInertiaSubgroup p) ^ k : ℤ_[p]ˣ) : ℤ_[p]) *
        ((σ : padicInertiaSubgroup p) • φ u)

def openSubgroupHomologyHodgeTate (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) : Prop :=
  ∀ U : Subgroup F, IsOpen (U : Set F) →
    ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ H ≤ H0 ∧ actionPreservesSubgroup p ρ H U ∧
      ∀ φ : U → ℂ_[p], isContinuousHomToCp p U φ →
        ∃ (n : ℕ) (c : Fin n → ℂ_[p]) (ψ : Fin n → U → ℂ_[p]) (k : Fin n → ℤ),
          (∀ i, isCyclotomicEigenHom p ρ U H (k i) (ψ i)) ∧ φ = fun u => ∑ i, c i * ψ i u

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
