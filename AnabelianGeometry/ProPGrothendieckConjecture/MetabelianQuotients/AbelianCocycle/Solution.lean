import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PointBlocks.Main

namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.CompleteCurveLocalTheorem AbsoluteGrothendieck.CompleteCurveLocalTheorem.Pt AbsoluteGrothendieck.CompleteCurveLocalTheorem.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open AbsoluteGrothendieck.W71.Pn (restriction_to_sigma_equivariant isAlgebraicOverSubfield_trans_of_genOver coboundary_of_vanishes_on_finite_index_normal norm_io_chi_le_one io_chi_one exists_normal_finite_index_fixing_finset ringAut_fixes_of_genOver isAlgebraicOverSubfield_generator_of_genOver weight_one_cocycle_is_coboundary solution_io_mem_FF
  isOpen_setOf_pow_dvd₃ exists_open_nhds_subset_image_fixer theta_apply_mem_gaussField_FF)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def ignoresCocycleFailure {X : Ctx p} {CC Y : Type} [NontriviallyNormedField CC] {H : Subfield CC} {U : Subgroup (padicInertiaSubgroup p)} (res : isometricAutFixing H →* U) (cc : RingAut CC → X.F) (f : X.F → Y) : Prop :=
  ∀ (σ τ : isometricAutFixing H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → f (cc (σ * τ).1) = f (cc σ.1 * X.ρ u (cc τ.1))
def pS {CC Y : Type} [NontriviallyNormedField CC] (H : Subfield CC) (cc : RingAut CC → Y) (W : Set Y) : Prop :=
  ∃ T : Finset CC, finsetAlgebraicOver H T ∧ ∀ σ : isometricAutFixing H, (∀ s ∈ T, σ.1 s = s) → cc σ.1 ∈ W
end
end ProPGrothendieck.MetabelianQuotients
