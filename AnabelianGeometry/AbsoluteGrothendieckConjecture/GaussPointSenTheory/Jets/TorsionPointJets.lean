import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.TaylorCoefficientAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogBoundedDerivation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.SenOperator.LogarithmAction

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd
  AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem taylorCoeffAt_zero {g : ℕ} (z : Fin g → ℂ_[p]) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (0 : MvPowerSeries (Fin g) ℂ_[p]) I = 0 := by
  unfold taylorCoeffAt
  simp

theorem taylorCoeffAt_sum {g : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin g → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r)
    {κ : Type*} (s : Finset κ) (f : κ → MvPowerSeries (Fin g) ℂ_[p])
    (hf : ∀ l ∈ s, f l ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (∑ l ∈ s, f l) I = ∑ l ∈ s, taylorCoeffAt z (f l) I := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeffAt_zero]
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl,
      taylorCoeffAt_add hr0 hzr (hf l (Finset.mem_insert_self l s))
        (Subring.sum_mem _ fun x hx => hf x (Finset.mem_insert_of_mem hx)) I,
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem taylorCoeffAt_mul {g : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin g → ℂ_[p]} (hzr : ∀ i, ‖z i‖ ≤ r)
    {f f' : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r)
    (hf' : f' ∈ tateAlgebraEqualRadius ℂ_[p] g r) (K : Fin g →₀ ℕ) :
    taylorCoeffAt z (f * f') K = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal K,
      taylorCoeffAt z f q.1 * taylorCoeffAt z f' q.2 := by
  rw [taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hzr hf hf' K]
  rfl

theorem a_deg_zero {g : ℕ} : multiIndexTotalDegree (0 : Fin g →₀ ℕ) = 0 := by
  rw [multiIndexTotalDegree_eq_sum]
  simp

theorem a_box_zero {g : ℕ} : multiIndicesDegreeLe g 0 = {0} := by
  ext I
  rw [mem_multiIndicesDegreeLe_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact eq_zero_of_multiIndexTotalDegree_eq_zero (by omega)
  · rintro rfl
    rw [a_deg_zero]

def twistedActionJetMap {h R k : ℕ} (B : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (z : Fin h → ℂ_[p])
    (ψ : Fin h → padicComplexPowerSeries p h) :
    (Fin R × multiIndexDegLe h k → ℂ_[p]) →ₗ[ℂ_[p]] (Fin R × multiIndexDegLe h k → ℂ_[p]) where
  toFun y jK := ∑ l, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal jK.2.1,
    taylorCoeffAt z (B jK.1 l) q.1 *
      ∑ I ∈ multiIndicesDegreeLe h (multiIndexTotalDegree q.2), extendByZeroMultiIndex y l I * coeff q.2 (∏ i, ψ i ^ (I i))
  map_add' y y' := by
    funext jK
    simp only [Pi.add_apply, extendByZeroMultiIndex_add, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a y := by
    funext jK
    simp only [Pi.smul_apply, extendByZeroMultiIndex_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun I _ => ?_
    ring

theorem a_jet_emb {h R k : ℕ} (z : Fin h → ℂ_[p]) (F : Fin R → padicIntMvPowerSeries p h) :
    jetCoeffsAt z k (fun i => MvPowerSeries.map (rankOneBaseCp p).ι (F i)) =
      fun jK => padicSeriesVecJet p k z F jK.1 jK.2.1 := by
  funext jK
  simp only [jetCoeffsAt, padicSeriesVecJet]
  rw [if_pos (mem_multiIndicesDegreeLe_iff.1 jK.2.2), taylorSeries_apply_eq_taylorCoeffAt]

theorem a_jet_lin {h R k : ℕ} {r : ℝ} (hr0 : 0 < r) {z : Fin h → ℂ_[p]}
    (hzr : ∀ i, ‖z i‖ ≤ r) {N : ℕ} (a : Fin N → ℂ_[p]) (u : Fin N → Fin R → padicComplexPowerSeries p h)
    (hu : ∀ q i, u q i ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    jetCoeffsAt z k (fun i => ∑ q, C (a q) * u q i) = ∑ q, a q • jetCoeffsAt z k (u q) := by
  funext jK
  simp only [jetCoeffsAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [taylorCoeffAt_sum hr0 hzr _ _ (fun q _ => Subring.mul_mem _ (MvPowerSeries.isRestricted_C _ _)
    (hu q _))]
  simp only [taylorCoeffAt_C_mul]

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
