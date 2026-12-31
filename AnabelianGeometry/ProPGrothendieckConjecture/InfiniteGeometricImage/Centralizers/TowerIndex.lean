import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerWeights
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Polynomial ProPGrothendieck.IR
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open MulAut (conj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {O V : Subgroup Y.Q} {s t σ : MulAut Y.Q} {f : Y.Q → ℤ_[p]} {S : ℤ_[p][X]} {q : ℤ_[p]ˣ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem padicInt_eq_zero_of_forall_pow_dvd₅ {a : ℤ_[p]} (h : ∀ j, (p : ℤ_[p]) ^ j ∣ a) : a = 0 := by_contra fun n => (FiniteMultiplicity.of_prime_left PadicInt.prime_p n).elim fun _ o => o (h _)
theorem cor_eq_sum_conj_out (o : IsOpen (O : Set Y.Q)) : ∃ _ : Fintype (V ⧸ O.subgroupOf V), ∀ (β : Y.Q → ℤ_[p]) z, AbsoluteGrothendieck.SurfaceGroupFreeCover.cor V O β z = ∑ q : V ⧸ O.subgroupOf V, β (q.out.1⁻¹ * z * q.out.1) := by
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (V ⧸ O.subgroupOf V)
  exact ⟨this, fun _ _ => finsum_eq_sum_of_fintype _⟩
variable (T : IsStrictInvariantTower s t) (o : IsOpen (V : Set Y.Q))
include T o
omit T o
end ProPGrothendieck.SO.C
