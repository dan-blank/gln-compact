import AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusGroupData

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer IrreducibleOnCofinalLayers cs)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) (O : Subgroup Q)
abbrev In (Q : Type) [Group Q] : Subgroup (MulAut Q) := MulAut.conj.range
def HomologyTrivialAutomorphisms : Subgroup (MulAut Q) := .closure {k | Continuous k ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l}
def HasFiniteOrderOnHomology (k : MulAut Q) : Prop := ∃ n : ℕ, n ≠ 0 ∧ k ^ n ∈ HomologyTrivialAutomorphisms p O
def InnerModuloSubgroup : Subgroup (MulAut Q) := .closure {k | ∀ y, (k y)⁻¹ * y ∈ O} ⊔ In Q
def IsScalarOnTwistedCohomology (k : MulAut Q) : Prop := ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ s, ∀ z ∈ ContinuousTwistedCocycles ψ, ∀ y y' : O, y' = k y → ψ y = 1 → z y' = s * z y
def HomologyTrivialActsByScalars : Prop := ∀ k ∈ G ⊓ HomologyTrivialAutomorphisms p O, IsScalarOnTwistedCohomology p O k
def IsContinuousActionWithInner {E : Type} [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) : Prop := (Continuous fun z : E × Q => κ z.1 z.2) ∧ In Q ≤ κ.range
def IsClosedOuterAutomorphismGroup : Prop := ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (κ : E →* MulAut Q), IsContinuousActionWithInner κ ∧ G = κ.range
structure LayerMatrixData where
  h : ℕ
  x : Fin h ⊕ Fin h → O
  χ : O →* SurfacePowerSeriesRing p h
  Φ : OrderValuationLatticeBasis p h
  ρ : HomologyTrivialAutomorphisms p O →* GL (Fin (2 * h - 2)) (LayerCoefficientField p h)
  uv : IsUniversalSurfaceCharacter x χ
  mat : ∀ (k : HomologyTrivialAutomorphisms p O) (y : _ → O) (J : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, (y i : Q) = k.1 (x i) ∧ IsSurfaceFoxVector x χ (y i) (J i)) → (ρ k⁻¹).1 = Φ.π * J.map (ge p h) * Φ.s
variable {p O} in
abbrev LayerMatrixData.im (L : LayerMatrixData p O) : Subgroup (GL (Fin (2 * L.h - 2)) (LayerCoefficientField p L.h)) := (G.subgroupOf (HomologyTrivialAutomorphisms p O)).map L.ρ
variable {E : Type} [Group E] [TopologicalSpace E]
end
def ForAllSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroup p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y, T p Y
def ForallClosedOuterAutomorphismGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Prop) : Prop := ForAllSurfaceGroups fun p _ Y => ∀ G, IsClosedOuterAutomorphismGroup G → T p Y G
def CharacteristicOpenBasis : Prop := ForAllSurfaceGroups fun p _ Y => (∀ U : OpenSubgroup Y.Q, ∃ O ≤ U.toSubgroup, IsOpenCharacteristicSubgroup O) ∧ (∀ G, IsClosedOuterAutomorphismGroup G → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
  (_ : TotallyDisconnectedSpace E) (κ : E →* MulAut Y.Q), IsContinuousActionWithInner κ ∧ G = κ.range ∧ Function.Injective κ ∧ ∀ W : OpenSubgroup E, ∃ O, IsOpenCharacteristicSubgroup O ∧ G ⊓ InnerModuloSubgroup O ≤ W.toSubgroup.map κ ⊔ In Y.Q) ∧ ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O →
  (∀ k, k ∈ HomologyTrivialAutomorphisms p O ↔ Continuous k ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l) ∧ (∀ k, k ∈ InnerModuloSubgroup O ↔ ∃ q, ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O) ∧ (∀ O' ≤ O, IsOpenCharacteristicSubgroup O' → HomologyTrivialAutomorphisms p O' ≤ HomologyTrivialAutomorphisms p O) ∧
  ∀ G, IsClosedOuterAutomorphismGroup G → IsClosedOuterAutomorphismGroup (G ⊓ InnerModuloSubgroup O) ∧ (G ⊓ InnerModuloSubgroup O).relIndex G ≠ 0 ∧ IsClosedOuterAutomorphismGroup (G ⊓ HomologyTrivialAutomorphisms p O ⊔ In Y.Q)
def LayerMatrixDataExists : Prop := ForAllSurfaceGroups fun p _ Y => ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → Nonempty (LayerMatrixData p O)
def LayerMatrixScalarCriterion : Prop := ForAllSurfaceGroups fun p _ Y => ∀ (O : Subgroup Y.Q) (L : LayerMatrixData p O), IsOpenCharacteristicSubgroup O → ∀ k, MatrixEntryCondition L.Φ.R ((L.ρ k).1 - 1) ∧ (SquareMatrixCondition (L.ρ k).1 ↔ IsScalarOnTwistedCohomology p O k.1) ∧ (IsScalarOnTwistedCohomology p O k.1 → ∃ s : SurfacePowerSeriesRing p L.h, constantCoeff s = 1 ∧
  ∀ ev : SurfacePowerSeriesRing p L.h →+* ℂ_[p], @Continuous _ _ (WithPiTopology.instTopologicalSpace _) _ ev → ∀ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp L.χ), ∀ y y' : O, y' = k.1 y → ev (L.χ y) = 1 → z y' = ev s * z y)
def FT : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => ∀ O (n : MulAut Y.Q), IsOpenCharacteristicSubgroup O → IR.LiesInFrattiniSubgroup p O → ActsIrreduciblyOnLayer p (cs G) O → Continuous n → (∀ g ∈ G ⊓ HomologyTrivialAutomorphisms p O, IsScalarOnTwistedCohomology p O (n * g * n⁻¹ * g⁻¹)) → HasFiniteOrderOnHomology p O n
end ProPGrothendieck.PowerSeriesLayers
