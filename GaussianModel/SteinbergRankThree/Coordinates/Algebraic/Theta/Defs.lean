import GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation
import GaussianModel.SteinbergRankThree.Coordinates.Laminations
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Potential
import GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import GaussianModel.SteinbergRankThree.Lamination.Dimension.Module.Defs
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.Cocycle

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Half Lam MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type}

def growth (y : AffineLeaf) : ℝ := ∑ j, potential y.1.vec (Metric.infDist (y.2 j) (Set.range y.1.form))

def weight (w₀ w : ℝ) (i : σ) (_ : AffineTransversal) (y : AffineLeaf) : ℝ≥0 := canon y.1 ^ Lam.expo w₀ i * (Real.exp (w * σ.N i * growth y)).toNNReal

def bundle (w₀ : ℝ) : Cocycle σ AffineLeaf Aff := (Lam.canonical w₀).comap ⟨⟨Aff.lin, rfl⟩, fun _ _ => rfl⟩ Prod.fst isFn_fst fun _ _ => rfl

def boxPoly (n r : ℕ) (z : Hs) (f : AffineLeaf → Cl) (y : AffineLeaf) : Cl := ∑ d : Jet Hs n, ∑ e : Jet (Fin 3 → Cl) r,
  MvPowerSeries.coeff (d.1.sumElim e.1) (taylor ((z, 0) : AffineLeaf) f) * monomialAt ((z, 0) : AffineLeaf) (d.1.sumElim e.1) y

variable (L : Cuts K AffineLeaf AffineTransversal) (Z : Set G) (z : Hs) (η : ℝ)

def cell (A : Addr → ℝ) : L.Sub :=
  ⨅ r : ℝ, LinearMap.ker (L.only (Z ×ˢ {u | r ≤ A (-u)}) * L.app fun i => boxPoly (Lam.expo η i) (Lam.expo r i) z)

def cellUnit : ℝ := L.unit * volume.real Z * η ^ 2 / 2 / density

end SteinbergRankThree.Coordinates.Theta
