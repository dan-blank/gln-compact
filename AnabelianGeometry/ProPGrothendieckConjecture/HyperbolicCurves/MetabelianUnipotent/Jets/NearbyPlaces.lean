import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.VanishingOrder
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.ExponentialGerms.ParallelRows
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.DifferenceQuotients

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Asymptotics ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} {V : A.P} {N N' : OpenSubgroup Y.Q} {ρ ρ' : Qb p} {b b' : X.Ω} {ψ c c' : Y.Q → ℂ_[p]} {j : ℕ} {L L' : ℂ_[p]}
variable (V N) in
theorem exists_sheet_of_openSubgroup : ∃ ρ b, A.LayerPlaceCondition N.toSubgroup V ρ b := ((padicSimpson_areEdgeRepresentatives p X Y.odd).2.1 _ _ _ _ _ (co_rc0 A.mp N) fun _ a => A.mp.ft a.1).1 V V.2
theorem exists_small_sheet_inf (h : A.LayerPlaceCondition N.toSubgroup V ρ b) (k : A.LayerPlaceCondition N'.toSubgroup V ρ' b') {δ : ℝ} (d : 0 < δ) :
    ∃ r, ‖r‖ ≤ δ ∧ A.LayerPlaceCondition (N ⊓ N').toSubgroup V r (b * b') ∧ ∀ W, A.IsNearbyPlace V r (b * b') W → A.IsNearbyPlace V ρ b W ∧ A.IsNearbyPlace V ρ' b' W := by
  obtain ⟨r, r0, r1⟩ := NormedField.exists_norm_lt (Qb p) (lt_min d (lt_min (norm_pos_iff.2 h.1) (norm_pos_iff.2 k.1)))
  simp only [lt_min_iff] at r1
  have h' := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ h _ h.2.1 r (norm_pos_iff.1 r0) r1.2.1.le
  have k' := (padicSimpson_areEdgeRepresentatives p X Y.odd).2.2 _ _ _ _ _ _ k _ k.2.1 r (norm_pos_iff.1 r0) r1.2.2.le
  have := s0_int Y.odd A.mp.rc.1 h' k'
  rw [show A.LayerAutomorphismSet N.toSubgroup ∩ A.LayerAutomorphismSet N'.toSubgroup = A.LayerAutomorphismSet (N ⊓ N').toSubgroup from Set.ext fun s => and_and_left.symm] at this
  exact ⟨r, r1.1.le, this, fun W m => ((mem_sheet_mul_iff h' k').1 m).imp (fun a => ⟨PP_mono (Metric.closedBall_subset_closedBall r1.2.1.le) a.1, a.2⟩)
    fun a => ⟨PP_mono (Metric.closedBall_subset_closedBall r1.2.2.le) a.1, a.2⟩⟩
variable (V) in
def j3F : Filter A.P where
  sets := {T | ∃ (N : OpenSubgroup Y.Q) (ρ : _) (b : _), A.LayerPlaceCondition N.toSubgroup V ρ b ∧ ∀ W, A.IsNearbyPlace V ρ b W → W ∈ T}
  univ_sets := let ⟨ρ, b, h⟩ := exists_sheet_of_openSubgroup V ⊤; ⟨⊤, ρ, b, h, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨N, ρ, b, h, k⟩ l => ⟨N, ρ, b, h, fun W m => l (k W m)⟩
  inter_sets := fun ⟨_, _, _, h, k⟩ ⟨_, _, _, h', k'⟩ => let ⟨r, _, a, o⟩ := exists_small_sheet_inf h h' one_pos; ⟨_, r, _, a, fun W m => ⟨k W (o W m).1, k' W (o W m).2⟩⟩
variable (V) in
def localParameterAt₂ (W : X.ValuationRings) : ℂ_[p] := (X.ev W A.t - X.ev V A.t : Qb p)
variable (V j ψ c L) in
def isJetCoefficient : Prop := (fun W => A.bz ψ c W - L * localParameterAt₂ V W ^ j) =o[j3F V] fun W => localParameterAt₂ V W ^ j
theorem isJetCoefficient_smul_add (a : ℂ_[p]) (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c') (h : isJetCoefficient V ψ c j L) (h' : isJetCoefficient V ψ c' j L') : isJetCoefficient V ψ (a • c + c') j (a * L + L') :=
  ((h.const_mul_left a).add h').congr_left fun W => by rw [twistedForm_smul_add A Y.odd W a z z']; ring
theorem formValue_zero_cocycle (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) (W : A.P) : A.bz ψ 0 W = 0 := by simpa using twistedForm_smul_add A Y.odd W 1 (dp_z0 z) (dp_z0 z)
theorem isJetCoefficient_zero (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c) : isJetCoefficient V ψ 0 j 0 := (isLittleO_zero _ _).congr_left fun W => by simp [formValue_zero_cocycle z]
variable {I : Type} {Ψ γ : I → Y.Q → ℂ_[p]} (z : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ (Ψ a) (γ a)) (n1 : ∀ a u, ‖γ a u‖ ≤ 1) (sm : ∀ ε > (0 : ℝ), ∃ N : OpenSubgroup Y.Q, ∀ a, ∀ u ∈ N, ‖Ψ a u - 1‖ ≤ ε)
  (o : ∀ a, ∀ i < j, isJetCoefficient V (Ψ a) (γ a) i 0)
include z n1 sm
include o
end ProPGrothendieck.HyperbolicCurves
