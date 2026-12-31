import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.LogarithmicDerivative

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃ AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

theorem eq_single_iff_forall_ne_eq_zero {h : ℕ} (i : Fin h) (n : Fin h →₀ ℕ) :
    n = Finsupp.single i (n i) ↔ ∀ j, j ≠ i → n j = 0 := by
  constructor
  · intro hn j hj
    rw [hn, Finsupp.single_apply, if_neg (Ne.symm hj)]
  · intro hn
    ext j
    rw [Finsupp.single_apply]
    split_ifs with hj
    · rw [hj]
    · exact hn j (Ne.symm hj)

theorem constantCoeff_leafCoordinates₂ (Y : leafFunctionData S L) (m : Fin S.g) :
    constantCoeff (leafCoordinates Y m) = 0 := by
  refine Fin.cases ?_ (fun l => ?_) m
  · simp [leafCoordinates, Y.leafCoord_constantCoeff]
  · simp [leafCoordinates, Y.transverseCoord_constantCoeff]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
