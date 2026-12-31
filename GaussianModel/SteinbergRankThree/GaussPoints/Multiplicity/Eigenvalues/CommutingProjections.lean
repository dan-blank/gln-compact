import GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Defs
import GaussianModel.RankTwo.SecondReduction.Eigenvalues.EigenvalueTheorem

noncomputable section
namespace SteinbergRankThree.Gauss.MatrixValuedPoint
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField RankTwoForms.Eigen
open scoped ENNReal

variable {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {F E : Lin} [Tensor F] [Tensor E] {k : SubField F} {e : Maass.PPoint k E}
  {R S : Set Site}

variable (x : MatrixValuedPoint e R) {X X' : F.Sub ι} {Y : F.Sub κ}

def ring (c : R.Countable) : OpRing E := commutant c fun Z => ∀ {κ : Type} [Finite κ] {Y : F.Sub κ}, On Rᶜ Y → Commuting R Z (x Y)

variable (exact : ∀ {ι : Type} [Finite ι] {X : F.Sub ι}, On Rᶜ X → rk (x X) = rk X)
include exact

attribute [irreducible] ring

end SteinbergRankThree.Gauss.MatrixValuedPoint
