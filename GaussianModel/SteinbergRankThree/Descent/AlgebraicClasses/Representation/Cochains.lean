import GaussianModel.SteinbergRankThree.ArithmeticGroup.InvariantMean
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Modulus
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SteinbergFormLemmas

noncomputable section

namespace SteinbergRankThree.Descent.Representation
open Filter Topology MeasureTheory InnerProductSpace Matrix BoundedContinuousFunction
open scoped MatrixGroups

variable [Datum]

variable (f : SteinbergForm)

def translates : Addrˣ →ᵇ AllPlacesGroup₂ →ᵇ ℂ :=
  let F (h : Addrˣ) : AllPlacesGroup₂ →ᵇ ℂ := .ofNormedAddCommGroup (fun x => f.φ (x.1 * h) x.2) (by fun_prop) 1 fun _ => f.norm_le ..
  .ofNormedAddCommGroup F (Metric.continuous_iff'.2 fun h ε e => by
    filter_upwards [((continuous_const_mul h⁻¹).tendsto' h 1 (by simp)).eventually (f.uniform _ (half_pos e))] with k near
    exact ((dist_le (half_pos e).le).2 fun x => by simpa [F, dist_eq_norm, mul_assoc] using near (x.1 * h) x.2).trans_lt (half_lt_self e))
    1 fun _ => (norm_le zero_le_one).2 fun _ => f.norm_le ..

@[simp] theorem translates_apply (h x) : translates f h x = f.φ (x.1 * h) x.2 := rfl

end SteinbergRankThree.Descent.Representation
