import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (Fam bc IsNaturalTensorDerivation)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers br IsPolynomialAlongLayer)
def lm {A : Type} (p : ℕ) [Fact p.Prime] [Ring A] [Algebra ℂ_[p] A] [TopologicalSpace A] (a : A) : A := limUnder atTop fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (a ^ p ^ k - 1)
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (𝓦 : Set (Subgroup Z.E)) (Θ : Fam p Z.E) {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
abbrev ch (e : Z.E) : ℤ_[p]ˣ := padicCyclotomicChar (Z.pr e)
def IsVirtuallyOuterModule : Prop := Continuous ρ ∧ Z.κ.ker ≤ ρ.ker ∧ ∀ᶠ q in 𝓝 1, ρ (Z.j q) = 1
def HoldsNearIdentityInKernel (R : Z.E → Prop) : Prop := ∀ I ∈ 𝓦, ∀ᶠ e in 𝓝 1, e ∈ I → Z.pr e = 1 → R e
def StableWithFiniteActions (M : Submodule ℚ_[p] (Fin n → ℚ_[p])) : Prop := (∀ e, ∀ v ∈ M, ρ e *ᵥ v ∈ M) ∧ HoldsNearIdentityInKernel 𝓦 fun e => ∀ v, ρ e *ᵥ v - v ∈ M ∧ (v ∈ M → ρ e *ᵥ v = v)
def IsInertiaFamily : Prop := 𝓦.Nonempty ∧ IsNaturalTensorDerivation ch 1 Θ ∧ (∀ I ∈ 𝓦, IsClosed (I : Set Z.E) ∧ Z.j.range ≤ I ∧ (∀ e, I.map (MulAut.conj e).toMonoidHom ∈ 𝓦) ∧ (∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) ∧ Z.pr e ∈ padicInertiaSubgroup p) ∧
    ∀ᶠ σ : padicInertiaSubgroup p in 𝓝 1, σ.1 ∈ I.map Z.pr) ∧ ∀ n (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]), IsVirtuallyOuterModule ρ →
  (HoldsNearIdentityInKernel 𝓦 (ρ · = 1) → ∀ I ∈ 𝓦, ProPGrothendieck.SurfaceGroupOuterActions.C.EventuallyMatrixRelation I Z.pr ρ (ProPGrothendieck.SurfaceGroupOuterActions.C.SenExponentialRelation (Θ _ ρ)) ∧ ∀ I' ∈ 𝓦, ∀ᶠ z : Z.E × Z.E in 𝓝 1, z.1 ∈ I → z.2 ∈ I' → Z.pr z.1 = Z.pr z.2 → ρ z.1 = ρ z.2) ∧
    (∀ M, StableWithFiniteActions 𝓦 ρ M → ∀ g y, Z.pr g = 1 → Θ _ ρ *ᵥ y = 0 → ((Θ _ ρ - 1) * Θ _ ρ * bc (ρ g)) *ᵥ y = 0) ∧ (IsNilpotent (Θ _ ρ) → HoldsNearIdentityInKernel 𝓦 (ρ · = 1))
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : Set (MulAut Y.Q)) (s : MulAut Y.Q) (e : ℂ_[p])
def HasGeneralizedWeight (β : ℂ_[p]) (l : Y.Q → ℂ_[p]) : Prop := ∃ m : ℕ, (fun f => lg s f - β • f)^[m] l = 0
end
end ProPGrothendieck.SO.F
