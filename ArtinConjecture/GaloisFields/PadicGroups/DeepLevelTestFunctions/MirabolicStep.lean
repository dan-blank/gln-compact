import ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ColumnSupport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.a5_avg
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.WhittakerUnipotentIntegral₂
variable {x : LocalCorrespondence.LF} {n : ℕ}

def IsUpperUnitriangularElement₂ (u : x.G n) : Prop := u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1

theorem IsUpperUnitriangularElement₂.mul {u v : x.G n} (hu : IsUpperUnitriangularElement₂ u) (hv : IsUpperUnitriangularElement₂ v) : IsUpperUnitriangularElement₂ (u * v) := by
  refine ⟨by rw [Units.val_mul]; exact hu.1.mul hv.1, fun i => ?_⟩
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i, hu.2, hv.2, one_mul]
  · intro t _ ht
    rcases lt_or_gt_of_ne ht with h | h
    · rw [hu.1 h, zero_mul]
    · rw [hv.1 h, mul_zero]
  · simp

theorem Near.one {r : ℝ} (hr : 0 ≤ r) : Near (1 : x.G n) r := fun i k => by simpa using hr

end ArtinGaloisProofs.a5_avg
