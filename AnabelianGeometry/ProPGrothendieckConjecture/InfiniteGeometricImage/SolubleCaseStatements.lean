import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.HyperbolicCurveStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.NormalSubgroupDescentDefs

noncomputable section
namespace ProPGrothendieck.SO
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
abbrev In : Subgroup (MulAut Y.Q) := MulAut.conj.range
variable {Y}
def HasMultiplier₂ (c : MulAut Y.Q) (u : ℤ_[p]ˣ) : Prop := Continuous c ∧ ∀ l l' : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (c ∘ Y.a) (c ∘ Y.b) l l' = u * om p Y.a Y.b l l'
def IsCompactOverInner (G : Subgroup (MulAut Y.Q)) : Prop := In Y ≤ G ∧ ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (κ : E →* MulAut Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) ∧ G = κ.range
abbrev pb (k : MulAut Y.Q) : Module.End ℂ_[p] (Y.Q → ℂ_[p]) := LinearMap.funLeft _ _ k
variable (O : Subgroup Y.Q)
def EqOnHomology (A B : Module.End ℂ_[p] (Y.Q → ℂ_[p])) : Prop := ∀ l, IsZeroExtendedHom O l → A l = B l
def IsUnipotentLogarithm (k : MulAut Y.Q) (N : Module.End ℂ_[p] (Y.Q → ℂ_[p])) : Prop := ∃ m, EqOnHomology O ((pb k - 1) ^ m) 0 ∧ N = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ (i + 1)
def IsVirtuallyUnipotentOnLayers (D : Subgroup (MulAut Y.Q)) : Prop := ∀ k ∈ D, ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (k ^ n) N
def IsVirtuallySolubleOnLayers (G : Subgroup (MulAut Y.Q)) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ (P : Subgroup G) (d : ℕ), P.index ≠ 0 ∧ ∀ e ∈ derivedSeries P d, EqOnHomology O (pb e.1.1) 1
def PowerKeptOnFlags (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ (r : ℕ) (W : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p])), W 0 = ⊥ ∧ (∀ l, l ∈ W r ↔ IsZeroExtendedHom O l) ∧ ∀ i, W i ≤ W (i + 1) ∧ ∀ l ∈ W (i + 1),
  pb (s ^ (n : ℕ)) l ∈ W (i + 1) ∧ (∀ k ∈ In Y, pb k l ∈ W (i + 1)) ∧ ∀ g ∈ G, pb (g * s ^ n * g⁻¹) l - pb (s ^ n) l ∈ W i
def IsInfiniteNodeFree (G : Subgroup (MulAut Y.Q)) : Prop := IsCompactOverInner G ∧ (In Y).relIndex G = 0 ∧ (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) ∧ ∀ x, ¬ HoldsForPowersOnAllLayers p G x
end
def ForallSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroup p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y, T p Y
end ProPGrothendieck.SO
