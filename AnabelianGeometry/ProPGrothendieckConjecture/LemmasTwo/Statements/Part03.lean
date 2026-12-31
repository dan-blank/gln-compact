import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08
import AnabelianGeometry.ProPGrothendieckConjecture.OpenImageReduction.SchreierFormula
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
abbrev PadicCoordinateGroup (p h : ℕ) [Fact p.Prime] := Multiplicative (Fin h → ℤ_[p])
section
variable {p : ℕ} [Fact p.Prime] {g n h : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p)
def ActionSendsTo (e : E) (x y : P) : Prop := X.j y = e * X.j x * e⁻¹
def ActionSetCondition (e : E) (A : Set P) : Prop := ∀ x y, ActionSendsTo X e x y → (x ∈ A ↔ y ∈ A)
variable {O : Subgroup P} (ψ : O →* ℂ_[p])
structure LocalTripod where
  D : Type
  [d1 : Group D] [d2 : TopologicalSpace D] [d3 : Pf D]
  T : CuspidalExtension.ProPSurfaceGroup p 0 3 D
  i : D →ₜ* P
  inj : Injective i
  lc : IsLocalCurveAction X ι (CuspGroups₄ T) i
  nm : ∀ q, (∀ d, q * i d * q⁻¹ ∈ Set.range i) → q ∈ Set.range i
attribute [instance] LocalTripod.d1 LocalTripod.d2 LocalTripod.d3
variable {X ι} (Y : LocalTripod X ι) (l : O →* PadicCoordinateGroup p h)
def LocalTripod.c (k : Fin 3) : Y.D := Y.T.c k (ofAdd 1)
variable (A : Set P) {F : Type} [Field F] [Algebra (Qb p) F] {M : IntermediateField (Qb p) F} (r : Ge M →* Y.D)
variable (X ι) [Pf P]
def TripodAuxCondition : Prop := ∃ κ : E → P → P, (∀ e q, ActionSendsTo X e q (κ e q)) ∧ SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·.1) Prod.snd (PairsOverPlace X.π.toMonoidHom ι)
end
end ProPGrothendieck.MotivicMarkedExtensions.G
