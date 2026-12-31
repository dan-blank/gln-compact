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
def GeometricInertiaUnion : Set (MulAut Y.Q) := {k | ∃ I ∈ 𝓦, ∃ e ∈ I, Z.pr e = 1 ∧ Z.κ e = k}
def GeometricInertiaClosure (P : Subgroup Z.E) : Subgroup Z.E := (Subgroup.closure {e | e ∈ P ∧ Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}).topologicalClosure
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : Set (MulAut Y.Q)) (s : MulAut Y.Q) (e : ℂ_[p])
def HasGeneralizedWeight (β : ℂ_[p]) (l : Y.Q → ℂ_[p]) : Prop := ∃ m : ℕ, (fun f => lg s f - β • f)^[m] l = 0
def LongLogWordsVanish : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ r, ∀ w : List S, w.length = r → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → w.foldr (lg ·.1) l = 0
def OnlyWeightsMoveOn (A : Set ℤ) (O : Subgroup Y.Q) : Prop := ∀ k ∈ S, ∀ β l, IsZeroExtendedHom O l → HasGeneralizedWeight s β l → lg k l ≠ 0 → ∃ a ∈ A, β = a * e
def OnlyWeightsMoveOnAllLayers (A : Set ℤ) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → OnlyWeightsMoveOn S s e A O
def IsNormalizedPowerSubgroup (U : Subgroup Y.Q) (D : Subgroup (MulAut Y.Q)) : Prop := IsCompactOverInner (D ⊔ In Y) ∧ s ∈ Subgroup.normalizer (D : Set _) ∧ (∀ k ∈ S, ∃ n ≠ 0, k ^ (n : ℕ) ∈ D) ∧ (∀ k ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p U k ∧ ∃ N, IsUnipotentLogarithm U k N) ∧
  ∀ k ∈ D, ∀ N : OpenSubgroup Y.Q, ∃ k' ∈ Subgroup.closure (S ∩ D), ∀ y, (k y)⁻¹ * k' y ∈ N
end
def ForallActionInertiaFamilies (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y), Set (Subgroup Z.E) → Fam p Z.E → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ (Z : Ac Y) 𝓦 Θ, (∀ e, Z.H2 e) → IsInertiaFamily 𝓦 Θ → T p Y Z 𝓦 Θ
def InertiaGeneralElement : Prop := ForallActionInertiaFamilies fun p _ _ Z 𝓦 Θ => ∀ I ∈ 𝓦, ∀ (n : ℕ → ℕ) (ρ : ∀ i, Z.E →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (P : OpenSubgroup Z.E),
  (∀ i, IsVirtuallyOuterModule (ρ i) ∧ HoldsNearIdentityInKernel 𝓦 (ρ i · = 1) ∧ ∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, IsNilpotent (ρ i e - 1)) → ∃ s ∈ I, ∃ φ : ℂ_[p] →+ ℂ_[p],
  φ (lm p (zC p (ch s))) = 1 ∧ ∀ i, (lm p (bc (ρ i s))).charpoly.roots.map φ = (Θ _ (ρ i)).charpoly.roots
def InertiaLongWordsVanish : Prop := ForallActionInertiaFamilies fun _ _ _ Z 𝓦 _ => IsVirtuallySolubleOnLayers Z.κ.range → LongLogWordsVanish (GeometricInertiaUnion 𝓦) ∧ ∀ U, IsOpenCharacteristicSubgroup U → ∃ P : OpenNormalSubgroup Z.E, (∀ e ∈ ⁅P.toSubgroup, P.toSubgroup⁆, ∃ N, IsUnipotentLogarithm U (Z.κ e) N) ∧ ∀ s, IsNormalizedPowerSubgroup (GeometricInertiaUnion 𝓦) (Z.κ s) U ((GeometricInertiaClosure 𝓦 P).map Z.κ)
end ProPGrothendieck.SO.F
