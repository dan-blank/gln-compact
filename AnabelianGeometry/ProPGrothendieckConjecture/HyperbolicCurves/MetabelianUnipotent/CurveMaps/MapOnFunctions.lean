import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.ExtensionOfConstants

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y₀ Y : ClosedProPSurfaceGroup p}
theorem exists_conjugate_lift_of_Ga {A : Cu X Y.Q} {M : IntermediateField (Qb p) X.Ω} {k : ProPGrothendieck.Ge M →* Y.Q} (hJ : A.J = X.PointwiseFixingSubgroup M) (i : InducesGroupMap A.J A.π .refl k) {s κ} (ga : A.IsCompatibleAutomorphismPair s κ) (u : ProPGrothendieck.Ge M) :
    ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ k v = κ (k u) := by
  obtain ⟨g1, g2⟩ := mk_pi hJ i (s := restrictScalarsAut₂ u) (u := u) fun _ => rfl
  obtain ⟨g3, -, g4⟩ := ga.2 _ g1
  obtain ⟨v, v1, v2⟩ := i _ g3
  exact ⟨v, fun y => (v1 _).symm.trans (congrArg (fun z => s (u.1 z)) (s.symm_apply_apply y)), by rw [v2, g4, g2]⟩
end ProPGrothendieck.HyperbolicCurves
