import GaussianModel.FormsAsCovers.NearClass.Archimedean.NormBound
import GaussianModel.FormsAsCovers.SheafTests.Main
import GaussianModel.FormsAsCovers.NearClass.Thick.Sheaf
import GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity
import GaussianModel.FormsAsCovers.NearClass.Lift.Uniform
import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.Main

noncomputable section

namespace FormsAsCovers.Near.Line
open GaussianFoundations.Laurent Filter Topology RamanujanBound RamanujanBound.Axes Grand.GradedComplexes Tests Tests.Cox FormsAsCovers.Near.Lift Arch
open Grand (PolyFun)
open Infinity.Norm (Setup)
variable {K P κ : Type} [OpField K] [Algebra ℚ K] {d : ℕ} {Y : Space P} {T : Tower K d P}

variable [NeZero d]

def Represents (H : T.space.Convex) (ζ : ℕ → Tests.Poly P) (ν : PolyFun (Space.under H) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (M : (T.whole.sheaves H R).Ob) x,
    Tendsto (fun j => (T.whole.sheaves H R).op (ζ j) (fun M => hilbert (IsomorphismClass.out M) 0) M) (hyperfilter ℕ) (𝓝 x) → ν (hilbert (IsomorphismClass.out M)) = x

end FormsAsCovers.Near.Line
