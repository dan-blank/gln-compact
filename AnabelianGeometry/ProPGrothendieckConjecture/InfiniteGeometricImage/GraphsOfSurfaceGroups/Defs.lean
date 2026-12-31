import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.ClassUpToUnit
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.JumpDivisors.Walls
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Pairs.InverseCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.DensityBound

namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
open ProPGrothendieck.SO.U (Og)
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (τ : Multiplicative ℤ_[p] →* MulAut F) (s : MulAut F) (q u : ℤ_[p]ˣ)
variable {k n : ℕ} (G : CuspidalGraphOfGroups F k n)
def KeepsFlagsWithExponent : Prop := ∃ I : G.Iso G, I.τ = .refl _ ∧ G.NatBy p G s u I
end
def ForallMarkedGraphs (T : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] (k n : ℕ), CuspidalGraphOfGroups F k n → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (k n g : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F), p ≠ 2 → AbsoluteGrothendieck.SecondMomentDistributions.ProP p F → G.Good p x g → G.Rig → T p F k n G
def PowersKeepFlags : Prop := ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ∀ (s : MulAut F) (u : ℤ_[p]ˣ) I, Continuous s → G.NatBy p G s u I → ∃ N ≠ (0 : ℕ), ∀ j : ℕ, KeepsFlagsWithExponent (s ^ (N * j)) (u ^ (N * j)) G
def ExponentIsMultiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (s : MulAut Y.Q) (u : ℤ_[p]ˣ) (x : Y.Q) : Prop := ∃ N ≠ (0 : ℕ), ∃ f, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p x (u ^ N : ℤ_[p]ˣ) (f⁻¹ * (s ^ N) x * f)
def MultiplierLinesOrthogonal : Prop := ForallSurfaceGroups fun p _ Y => ∀ (s : MulAut Y.Q) (u : ℤ_[p]ˣ), HasMultiplier₂ s u → ¬ IsOfFinOrder u → ∀ x y, ExponentIsMultiplier s u x → ExponentIsMultiplier s u y → Og x y
end ProPGrothendieck.SO.SurfaceGraphMultiplier
