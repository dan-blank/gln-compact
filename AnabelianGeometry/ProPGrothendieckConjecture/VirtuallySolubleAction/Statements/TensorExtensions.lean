import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.BoundedFunctions

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [Fintype I] (N : Set (V → V)) (χ : I → Pt p V) (g : I → V → ℂ_[p]) (ω : Pt p V)
def tv (x : V) (a : Finset I → ℂ_[p]) (S : Finset I) : ℂ_[p] := ∑ J ∈ S.powerset, ω x * (∏ i ∈ J, χ i x) * (∏ i ∈ S \ J, g i x) * a J
def IsTensorCocycle (b : V → Finset I → ℂ_[p]) : Prop := Continuous b ∧ ∀ x y, b (x * y) = b x + tv χ g ω x (b y)
def IsGoodPointOfFamily (Y : Fa p V) (ψ : Pt p V) : Prop := ψ ≠ 1 ∧ yk N ψ (Y ψ) = Y ψ ∧ HoldsOffThinSet fun χ => Module.finrank ℂ_[p] (Y ψ) = Module.finrank ℂ_[p] (Y χ) ∧ Module.finrank ℂ_[p] (pp Y ψ) = Module.finrank ℂ_[p] (pp Y χ)
abbrev co (Ψ : Pt p (I → V)) (i : I) : Pt p V := Ψ.comp (.mulSingle (fun _ => V) i)
end
def A4 (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (U : Subgroup Q), Set (U → U) → Fa p U → Fa p U → Prop) : Prop := ForAllGroupsAndCharacteristicLayers (AY' fun p _ Q _ _ G U₀ Y _ => ∀ (X : ∀ U : Subgroup Q, Fa p U) n, IsPersistentOfRank G U₀ X n →
  (∀ U ≤ U₀, IsOpen (U : Set Q) → X U ≤ Y U ⊓ pp (Y U)) → ∀ U ≤ U₀, IsOpen (U : Set Q) → HoldsForDeepGroups p G U fun N => T p Q U N (Y U) (X U))
end ProPGrothendieck.VirtuallySolubleAction
