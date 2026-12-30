import ZilberPink.Shimura.HermitianDomains.SubdomainDimension
import ZilberPink.Shimura.HermitianDomains.DerivationExponential
import ZilberPink.Shimura.HermitianDomains.UnipotentAutomorphisms

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
open Complex Filter Topology
variable {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y b : CoordVector D.n ℝ}

theorem exists_killingForm_orthogonal_decomposition {n : ℕ} {L : LieLat n} {R : Type} [Field R] (V : Submodule R (CoordVector n R))
    (h : ∀ w ∈ V, (∀ x ∈ V, w ⬝ᵥ killingFormMatrix L R *ᵥ x = 0) → w = 0) (z : CoordVector n R) :
    ∃ b ∈ V, ∀ x ∈ V, (z - b) ⬝ᵥ killingFormMatrix L R *ᵥ x = 0 := by
  obtain ⟨b, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm
    (f := (toBilin' (killingFormMatrix L R)).restrict V)).1 ((injective_iff_map_eq_zero _).2 fun w e => Subtype.ext (h w w.2 fun x a =>
      (toBilin'_apply' _ _ _).symm.trans (LinearMap.congr_fun e ⟨x, a⟩))) (toBilin' (killingFormMatrix L R) z ∘ₗ V.subtype)
  refine ⟨b, b.2, fun x a => ?_⟩
  rw [sub_dotProduct, sub_eq_zero, ← toBilin'_apply', ← toBilin'_apply']
  exact (LinearMap.congr_fun e ⟨x, a⟩).symm
theorem killingForm_nondegenerate_realSpan (h : D.Nor U y) : ∀ w ∈ rs U, (∀ x ∈ rs U, w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ x = 0) → w = 0 :=
  fun w a k => by_contra fun w0 => (killingForm_cartanInvolution_neg h.1 w0).ne
    (k _ (add_mem a ((rs U).smul_mem _ (bracket_mem_of_mem_realSpan h.2.2 _ (bracket_mem_of_mem_realSpan h.2.2 w a)))))
theorem killingForm_ratCast_eq_zero_on_realSpan {w : CoordVector D.n ℚ} (h : ∀ x ∈ U, w ⬝ᵥ killingFormMatrix D.L ℚ *ᵥ x = 0) : ∀ x ∈ rs U, cq w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ x = 0 :=
  fun x a => (toBilin'_apply' _ _ _).symm.trans ((realSpan_le_iff (W := LinearMap.ker (toBilin' (killingFormMatrix D.L ℝ) (cq w)))).2 (fun z c =>
    (toBilin'_apply' _ _ _).trans (by
      simpa [cq, killingFormMatrix, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (h z c))) a)
theorem projMinus_projPlus_idempotent (h : y ∈ D.X) : D.pm y * D.pm y = D.pm y ∧ D.pl y * D.pl y = D.pl y := by
  rw [projMinus_eq_gradingProjector, pl_eq_plH_hc]
  exact fil (isCubeEqSelfElement_of_mem_pts (connectedComponentIn_subset _ _ h)) (by rw [sub_self, sub_self])

end ShimuraZilberPink.L
