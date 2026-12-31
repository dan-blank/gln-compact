import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open MvPowerSeries IsUltrametricDist
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [hp : Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {o : Subring (PadicAlgCl p)}
def llr (L : ProfiniteLayer W) (n : ℕ) : L.O →* Multiplicative (Fin L.d → ZMod (p ^ n)) :=
  (AddMonoidHom.toMultiplicative ((PadicInt.toZModPow n).toAddMonoidHom.compLeft _)).comp L.l.toMonoidHom
variable (Φ : UniversalCharacter₂ L o) {n : ℕ} {b : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p}
variable (hE : ∀ (ζ : Fin L.d → PadicAlgCl p) n, (∀ i, ζ i ^ p ^ n = 1) → ∃! a : MvPowerSeries (Fin L.d) o →+* PadicAlgCl p, IsTorsionPointEvaluation a ∧ ∀ i, a (1 + X i) = ζ i)
include hE
variable [CompactSpace o]
variable {U : Subgroup E} {j : U → MvPowerSeries (Fin L.d) o} (hj : ∀ x y, j (x * y) = j x * Φ.γ x (j y)) (j1 : ∀ x, constantCoeff (j x) = 1)
include hj j1
variable {y : U} (hy : ∀ x, llr L 1 (L.κ y x) = llr L 1 x) (o2 : p ≠ 2)
include hy
include o2
variable (cm : ∀ x y : E, x * y * x⁻¹ * y⁻¹ ∈ W.G) (fo : ∀ a, IsTorsionPointEvaluation a → ∀ x : U, a ∘ Φ.γ x = a → x.1 ∈ W.G → IsOfFinOrder (a (j x)))
include cm fo
end
end ProPGrothendieck.MarkedExtensions₂.B
