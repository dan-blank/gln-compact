import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [Group E] [TopologicalSpace E] [Pf E] {j : Q →* E} (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p)
  (c : Multiplicative ℤ_[p] →ₜ* Q)
abbrev d1x (e : E) : ℤ_[p] := (padicCyclotomicChar (r e) : ℤ_[p]ˣ)
def d1R (e : E) (t : Q) : Prop := κ e (c (ofAdd 1)) = t * c (ofAdd (d1x r e)) * t⁻¹
variable {κ r c} (ax : IsFiniteIndexLocalAction j κ r)
include ax
end ProPGrothendieck.MotivicMarkedExtensions.W
