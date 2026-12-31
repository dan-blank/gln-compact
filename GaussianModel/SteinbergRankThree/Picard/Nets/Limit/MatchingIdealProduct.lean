import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Pullback
import GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.EdgeIdealBounds
import GaussianModel.SteinbergRankThree.Picard.Nets.Coordinates

noncomputable section

namespace SteinbergRankThree

open GaussianFoundations Maass RankTwoForms Half Lam Filter Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ V : Type} [Fintype ι] [Fintype κ] [Fintype V] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq V] (S : TwoBlocks ι κ V) {ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0} {τ : σ → (κ → G) → (κ → Hs) → ℝ≥0}

namespace Picard

variable {R : Roots K V} (A : R.At)

namespace Edge

variable {J : Type} [Fintype J]

omit [DecidableEq V] in
def ends (e : Edge V) : Bool ↪ V := ⟨(cond · e.a e.b), by rintro (_ | _) (_ | _) <;> simp [e.ne, e.ne.symm]⟩

def sub (e : Edge V) (t : ℝ) : K.Sub Unit :=
  (A.comap e.ends).source.sub ((A.comap e.ends).framings.ideal fun i g z => graphGap true false e.U g z ^ expo t i)

end Edge
end Picard
end SteinbergRankThree
