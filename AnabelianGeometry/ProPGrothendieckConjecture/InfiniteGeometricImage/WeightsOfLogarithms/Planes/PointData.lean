import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GeneratorValueStatements
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LeafAction.UnipotentCommutators
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Planes.LongWords
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.LieAlgebra

noncomputable section
namespace ProPGrothendieck.SO.F
open PowerSeries Matrix ProPGrothendieck.SO.P ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
attribute [local instance 2000] tR
variable {p : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {G : Subgroup (MulAut Q)} {U : Subgroup Q} {θ d : MulAut Q →₀ ℂ_[p]} {x : Q → ℂ_[p]} {a : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]}
  {h : ℕ} {z : Fin h ⊕ Fin h → U} {β : ℂ_[p]} {E c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧}
variable (x a U) in
def t4P : Prop := IsZeroExtendedHom U x ∧ (∃ N, ∀ y, (a y).natDegree ≤ N) ∧ ∀ n, IsZeroExtendedHom U fun y => (a y).coeff n
variable (x a t z) in
def t4R (L : (Q → ℂ_[p]) → Q → ℂ_[p]) (M : U → Fin h ⊕ Fin h → PolynomialPowerSeries ℂ_[p]⟦X⟧) : Prop := ∀ y, (∀ e i n, cf i (n + 1) 0 (M y e) = 0) ∧ (∀ c ∈ ContinuousTwistedCocycles t, L (Function.extend (↑) c 0) y = ∑ e, cf 0 0 0 (M y e) * c (z e)) ∧
  (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i n j, L (xt i n j c) y = cf i n j (∑ e, M y e * c (z e))) ∧ ∀ c ∈ PlaneCocycles (PlaneCharacter x 0 t), ∀ i n, L (xt i n 0 c) y = cf i n 0 (∑ e, M y e * c (z e))
variable (p G z) in
def cocyclePointHypotheses : Prop := AdK p G ∧ IsOpen (U : Set Q) ∧ (∀ k ∈ G, ∀ y ∈ U, k y ∈ U) ∧ (∀ t : U →* ℂ_[p], (∀ e, t (z e) = 1) → t ∈ FiniteOrderCharacters₂ p U → t = 1) ∧ (∀ (t : U →* ℂ_[p]) c, c ∈ ContinuousTwistedCocycles t → c ∘ z = 0 → c = 0) ∧ ∀ x a, t4P U x a → ∀ t ∈ FiniteOrderCharacters₂ p U,
  (∀ w, SurfaceGroupOuterActions.mu (PlaneCharacter x a t ∘ z - 1) w = 0 ↔ ∃ c ∈ PlaneCocycles (PlaneCharacter x a t), c ∘ z = w) ∧ (∀ c ∈ PlaneCocycles (PlaneCharacter x a t), ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) ∧ PlaneCharacter x a t - 1 ∈ PlaneCocycles (PlaneCharacter x a t) ∧ ∀ k ∈ G, ∃ M, t4R x a t z (lg k) M
variable (K : cocyclePointHypotheses p G z) (n : t4P U x a) (ht : t ∈ FiniteOrderCharacters₂ p U)
include K n ht
end ProPGrothendieck.SO.F
