import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part07
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part13
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part03.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Main
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part08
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
def IsUniversalCharacter₃ (χ : PadicCoordinateGroup p h →* MvPowerSeries (Fin h) ℤ_[p]) : Prop := Continuous χ ∧ ∀ i, χ (ofAdd (Pi.single i 1)) = 1 + MvPowerSeries.X i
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
def ForallLocalTripods (T : ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (K Ω P E : Type) [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* Qb p), LocalTripod X ι → Prop) : Prop :=
  ForallMarkedExtensions fun p _ g n K Ω P E _ _ _ _ _ _ _ _ X => ∀ ι Y, T p g n K Ω P E X ι Y
def IsTripodField {p : ℕ} [Fact p.Prime] {g n : ℕ} {K Ω P E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {X : Mx (cy p K Ω) g n P E} {ι} (Y : LocalTripod X ι)
    {F : Type} [Field F] [Algebra (Qb p) F] (u : F) (r : Ge (IntermediateField.adjoin (Qb p) {u}) →* Y.D) : Prop := (∃ C, SurfaceActionLimitTower.IsHyperbolicCurveProGroup p {p} (CuspGroups₄ Y.T) _ C r) ∧
  (∃ ζ : ℕ → Qb p, ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ∀ (k : Fin 2) y (t : Y.D →* Multiplicative (ZMod (p ^ m))), y ^ p ^ m = u - (k : ℕ) → IsLocallyConstant t → (∀ j : Fin 2, t (Y.c j.castSucc) = ofAdd (if j = k then 1 else 0)) →
    ∀ s, s.1 y = ζ m ^ (t (r s)).toAdd.val • y) ∧ (∃ (k : IntermediateField ℚ_[p] (Qb p)) (f : AbsoluteGenusZero.N.GaloisGroupOverLine k u →* E), FiniteDimensional ℚ_[p] k ∧ Continuous f ∧ ∀ γ, CurveTowers.ExtendsImageOnConstants ι X.π.toMonoidHom γ.toRingEquiv (f γ) ∧
      CurveTowers.ActsByRelation r γ.toRingEquiv fun d d' => ActionSendsTo X (f γ) (Y.i d) (Y.i d')) ∧ ∀ (γ : RingAut F) (σ : RingAut (Qb p)), γ u = u → AbsoluteGenusZero.Og γ σ → ∃ κ : AbsoluteGenusZero.CuspidalAut Y.T, AbsoluteGenusZero.ActsByCuspidalAut r γ κ ∧ AbsoluteGenusZero.CuspidalAut.PreservesLayerAndCuspClasses κ ⊤ ∧ κ.1.2.1 = cyclotomicCharacter _ p σ
def K0 : Prop := ForallLocalTripods fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Y => ∃ (F : Type) (_ : Field F) (_ : Algebra (Qb p) F) (_ : IsAlgClosed F) (u : F) (r : _), IsTripodField Y u r
end ProPGrothendieck.MotivicMarkedExtensions.G
