import GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.Kernel

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Separation.Tubes

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} (𝓜 : Model W σ)

structure Path where
  L : Lin
  [tensor : Tensor L]
  [valued : ValuedField L]
  (x y : Galois.Point 𝓜.Fn L)
  const {X : 𝓜.Fn.Sub Unit} : 𝓜.v.const X → y X = x X
  flat (X Y : 𝓜.Fn.Sub Unit) : exc (y X) (y Y) ≤ exc (red (y X)) (red (y Y))

attribute [instance] Path.tensor Path.valued

variable {𝓜} {R : 𝓜.S.Laws} {X : 𝓜.Fn.Sub Unit} {ε θ θ' : ℝ}

namespace Path
variable (π : Path 𝓜)

def far (X : 𝓜.Fn.Sub Unit) (θ : ℝ) : ℝ := excMod θ (π.y X) (π.x X)

def gap (X : 𝓜.Fn.Sub Unit) : ℝ := exc (red (π.y X)) (red (π.x X))

abbrev move (φ : W.pairs) : Path 𝓜 where
  L := π.L
  x := π.x.comp (𝓜.act φ).toPoint
  y := π.y.comp (𝓜.act φ).toPoint
  const c := π.const (const_act 𝓜 φ c)
  flat _ _ := π.flat ..

@[simp] theorem far_move (φ X) : (π.move φ).far X = π.far (𝓜.act φ X) := rfl

end Path

end SteinbergRankThree.Gauss.Count
