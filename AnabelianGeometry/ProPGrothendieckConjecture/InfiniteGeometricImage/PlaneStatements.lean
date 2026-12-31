import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LeafStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (K : Subgroup (MulAut Q)) (θ d : MulAut Q →₀ ℂ_[p]) (α β : ℂ_[p]) {U : Subgroup Q} (x : Q → ℂ_[p]) (a : Q → Polynomial ℂ_[p])
variable (U) in
def IsWeightPlane : Prop := IsZeroExtendedHom U x ∧ x ≠ 0 ∧ lw θ x = α • x ∧ lw d x = 0 ∧ (∃ N, ∀ y, (a y).natDegree ≤ N) ∧ ∀ n f, (f = fun y => (a y).coeff n) → IsZeroExtendedHom U f ∧ lw d f = (if n = 0 then x else 0) ∧ lw θ f = β • f + fun y => (a y).derivative.coeff n
def ad (j : ℕ) : (Q → ℂ_[p]) → Q → ℂ_[p] := (fun A => br (lw θ) A + (β - α) • A)^[j] (lw d)
def IsOneWeightModulo (m : ℕ) : Prop := ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ ∀ φ ∈ S, ad θ d α β m φ = lw b φ
def AdjointWordsNilpotent : Prop := ∀ φ, IsPolynomialAlongLayer φ → ∃ N, ∀ l : List ℕ, l.length = N → l.foldr (ad θ d α β) φ = 0
def tj (e : ℂ_[p]) (j : ℕ) (ψ : U →* ℂ_[p]) : ℂ_[p] := LinearMap.trace _ _ ((Classical.epsilon fun A : Module.End ℂ_[p] (ContinuousTwistedCocycles ψ) => ∀ c y, (A c).1 y = lw θ (Function.extend (↑) c.1 0) y.1) ^ j) - if ψ = 1 then e ^ j else 0
variable (t : U →* ℂ_[p]) (E : U → PolynomialPowerSeries ℂ_[p]⟦X⟧)
def PlaneCharacter (y : U) : PolynomialPowerSeries ℂ_[p]⟦X⟧ := mk fun j => (t y / j.factorial) • (.C (rescale (x y) (exp _)) * (a y ^ j).map C)
def PlaneCocycles : Submodule (PolynomialPowerSeries ℂ_[p]⟦X⟧) (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) := .span _ {c | (∀ i n j, Continuous (cf i n j ∘ c)) ∧ ∀ y z, c (y * z) = c y + E y * c z}
variable (p U) in
def K3 : Subgroup (MulAut Q) := HomologyTrivialStabilizer p K U ⊓ Subgroup.closure {k | ∀ φ : Q → ℂ_[p], Continuous φ → (∀ l : List Q, l.length = 3 → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0) → ∀ y ∈ U, φ (k y) = φ y}
end
def ForallWeightPlanes (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]) (_ _ : ℂ_[p]) (_ : Subgroup Q), (Q → ℂ_[p]) → (Q → Polynomial ℂ_[p]) → Prop) : Prop :=
  ForAllGroupRingPairs fun p _ Q _ _ _ G θ d U => ∀ α β x a, α ≠ 0 → IsWeightPlane θ d α β U x a → T p Q G θ d α β U x a
def ForallUnipotentAtTorsion (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (_ : Subgroup (MulAut Q)) (_ _ : MulAut Q →₀ ℂ_[p]) (_ _ : ℂ_[p]) (_ : Subgroup Q), (Q → ℂ_[p]) → (Q → Polynomial ℂ_[p]) → Prop) : Prop :=
  ForallWeightPlanes fun p _ Q _ _ G θ d α β U x a => ∀ K ≤ HomologyTrivialStabilizer p G U, (∃ G' ≤ G, G'.relIndex G ≠ 0 ∧ G' ≤ Subgroup.normalizer (K : Set _)) → (∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles K ψ) → T p Q K θ d α β U x a
def NoPlaneInnerError : Prop := ForallWeightPlanes fun _ _ _ _ _ G θ d α β U _ _ => ∀ m, MulAut.conj.range ≤ G → IsOneWeightModulo (U.map MulAut.conj) θ d α β (m + 1) → (α = β → m = 0 ∨ AdjointWordsNilpotent θ d α β) → ¬ HasWeightSigns α β
def NoPlaneConstantMoments : Prop := ForallUnipotentAtTorsion fun p _ _ _ _ K θ d α β U _ _ => ∀ m e, IsOneWeightModulo K θ d α β (m + 1) → (α = β → AdjointWordsNilpotent θ d α β) → (∀ j ≤ 2, ∀ t ∈ FiniteOrderCharacters₂ p U, tj θ e j t = tj θ e j (1 : U →* _)) → ¬ HasWeightSigns α β
def R3 : Prop := ForallSurfaceGroups fun p _ Y => ∀ D (U : Subgroup Y.Q), IsCompactOverInner D → IsVirtuallyUnipotentOnLayers D → IsOpenCharacteristicSubgroup U → ∀ ψ ∈ FiniteOrderCharacters₂ p U, IsUnipotentOnCocycles (K3 p D U) ψ
def ConstantMomentsOrInnerKernel : Prop := ForallSurfaceGroups fun p _ Y => ∀ G (s : MulAut Y.Q), IsInfiniteNodeFree G → PowerKeptOnFlags G s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → ∀ O, IsOpenCharacteristicSubgroup O → ∃ U ≤ O, IsOpenCharacteristicSubgroup U ∧ ((∃ e : ℂ_[p], ∀ j ≤ 2, ∀ t ∈ FiniteOrderCharacters₂ p U, tj (.single s 1) e j t = tj (.single s 1) e j (1 : U →* _)) ∨ K3 p G U ≤ U.map MulAut.conj)
end ProPGrothendieck.SO.P
