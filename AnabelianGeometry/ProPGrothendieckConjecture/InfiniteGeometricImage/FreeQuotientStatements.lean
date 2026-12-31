import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleCaseStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.DeepGroups
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FilledCusp

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers FiniteOrderCharacters₂)
open ProPGrothendieck.IR (IsActionOnCohomology IsUniversalSurfaceCharacter IsIntersectionNumberWith SurfacePowerSeriesRing)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable (p : ℕ) [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] (K : Subgroup V)
def IsFreeProPQuotient : Prop := ∃ (n : ℕ) (x : Fin n → V), ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → ∀ α, ∃! t : V →* P, IsLocallyConstant t ∧ K ≤ t.ker ∧ t ∘ x = α
variable {p}
def IsUniversalNormHom {A : Type} [CommGroup A] [TopologicalSpace A] (f : V →* A) : Prop := ∀ (N : Subgroup V) [N.FiniteIndex], IsOpen (N : Set V) → K ≤ N → ∃ m : N →* A, Continuous m ∧ K.subgroupOf N ≤ m.ker ∧ f = m.transfer
end
def AV (T : ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (V : Type) [Group V] [TopologicalSpace V] [MeasureValuedCocycles.Pf V] (s : Finset V),
  AbsoluteGrothendieck.SecondMomentDistributions.ProP p V → Dense (Subgroup.closure (s : Set V) : Set V) → T p V
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (X : Subgroup Y.Q → Subgroup Y.Q) (U : Subgroup Y.Q) (k : MulAut Y.Q)
def IsSaturatedLatticePreimage (B : Subgroup Y.Q) : Prop := ∀ y, y ∈ B ↔ y ∈ U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ b ∈ B, l b = 0) → l y = 0
def Kb (B : Subgroup Y.Q) : Prop := Continuous k ∧ ∀ y, (k y ∈ U ↔ y ∈ U) ∧ (y ∈ U → k y * y⁻¹ ∈ B)
def HasRootsOnCharacters (B : Subgroup Y.Q) {r : ℕ} (t : Fin r → U) : Prop := ∀ (k' : U → U) (ψ : U →* ℂ_[p]) A (a : ℂ_[p]), (∀ y, (k' y : Y.Q) = k y) → Continuous ψ → ψ ≠ 1 → B.subgroupOf U ≤ ψ.ker → IsActionOnCohomology ψ k' A →
  LinearMap.det (a • 1 - A) = ∏ i, (a - ψ (t i))
def PreservesSubgroupFamily : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ y ∈ X U, k y ∈ X (U.map k.toMonoidHom)
def IsSubgroupTower : Prop := (∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → IsSaturatedLatticePreimage U (X U) ∧ ∀ U' ≤ U, IsOpen (U' : Set Y.Q) → X U' ≤ X U) ∧ ∀ k ∈ In Y, PreservesSubgroupFamily X k
def PowerHasSingleRoot : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∃ n ≠ 0, ∃ (r : ℕ) (t : U), Kb U (k ^ (n : ℕ)) (X U) ∧ HasRootsOnCharacters U (k ^ n) (X U) fun _ : Fin r => t
def FrattiniTowerStep : ℕ → Subgroup Y.Q := fun i => (fun V => .closure {y ∈ V | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → (∀ b ∈ X V, f b = 0) → f y = 0})^[i] U
abbrev FrattiniTowerIntersection : Subgroup Y.Q := ⨅ i, FrattiniTowerStep X U i
def IsPairingDual (y : Y.Q) (l : U →* Multiplicative ℤ_[p]) : Prop := ∃ (h : ℕ) (x : _ → U) (χ : _ →* SurfacePowerSeriesRing p h) (l' : Y.Q → ℂ_[p]) (c : ℤ_[p]ˣ), IsUniversalSurfaceCharacter x χ ∧ IsIntersectionNumberWith p x y l' ∧ ∀ z : U, l' z = zC p (c * (l z).toAdd)
def LogarithmCommonKernel (D : Set (MulAut Y.Q)) (U : Subgroup Y.Q) : Subgroup Y.Q := .closure {y ∈ U | ∀ k ∈ D, ∃ n ≠ 0, U.map (k ^ (n : ℕ)).toMonoidHom = U ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ n) y) = l y}
end
def T1 : Prop := ForallSurfaceGroups fun _ _ Y => ∀ X (O : Subgroup Y.Q) (k : MulAut Y.Q), IsSubgroupTower X → IsOpen (O : Set Y.Q) → Continuous k → IsVirtuallyUnipotentOnLayers (.zpowers k) → PreservesSubgroupFamily X k → PowerHasSingleRoot X k → ∃ n ≠ 0, ∃ q ∈ O, ∀ u, u = k ^ (n : ℕ) * MulAut.conj q → Kb O u (FrattiniTowerIntersection X O) ∧ ∀ i, ∃ N, IsUnipotentLogarithm (FrattiniTowerStep X O i) u N
end ProPGrothendieck.SO.U
