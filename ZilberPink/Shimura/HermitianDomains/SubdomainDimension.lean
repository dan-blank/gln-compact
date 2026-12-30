import ZilberPink.Shimura.HermitianDomains.RationalSubspaceSpans
import ZilberPink.Shimura.Counting.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ShimuraZilberPink.L
open Matrix Module
open Complex Filter Topology
variable {D : LieLatticeDatum} {U : RationalSubspace₃ D.n} {x y b : CoordVector D.n ℝ}

theorem killingForm_cartanInvolution_neg (h : y ∈ D.X) {w : CoordVector D.n ℝ} (w0 : w ≠ 0) :
    w ⬝ᵥ killingFormMatrix D.L ℝ *ᵥ (w + (2 : ℝ) • ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ w) < 0 := by
  have := (connectedComponentIn_subset _ _ h).2.dotProduct_mulVec_pos w0
  rwa [star_trivial, neg_mulVec, dotProduct_neg, neg_pos, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two,
    ← mulVec_mulVec] at this
end ShimuraZilberPink.L
