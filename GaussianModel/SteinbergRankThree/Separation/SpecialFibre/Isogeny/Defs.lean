import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Statements

noncomputable section
namespace SteinbergRankThree.Separation
open GaussianFoundations Filter Topology
open scoped Pointwise

variable [Datum] {K : Lin} [Tensor K]

namespace Coords
variable (𝒞 : Coords K) (P : Val K) (good : Val K → CMPoint → Prop)

structure IsWeil (y : CMPoint) (e : Addr) (s : ℕ → ℝ) (h : ℕ → Addrˣ) (γ : ℕ → Gt) : Prop extends 𝒞.IsFrobenius P y s h where
  large : Tendsto s atTop atTop
  fixed (n) : γ n • y = y
  real (n) : realMat (γ n).1.1 = realMat (h n).1
  limit : Tendsto (fun n => (γ n).1.1) atTop (𝓝 (1 - e))

end Coords
end SteinbergRankThree.Separation
