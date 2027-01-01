import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.NullVectorImage
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Tame.BlockRanks
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.FrameMatrix

noncomputable section

namespace FormsAsCovers.Summit.Far.Tame

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set _root_.FormsAsCovers.Summit.Near GenericFibreTheory.Rational
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Submodule (span)

section
variable {K α ι : Type} [OpField K] [Fintype α] [Fintype ι]

def extent (v : ι → α → K) : ℝ := (Rk (span Kᵐᵒᵖ (range v)) ⊥).toReal

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {n : Deg H → ℕ} (R : Matrices Y.all 𝕋.base.C n)
  {a b u : Deg H} {s : Y.Ring} {η ρ r : ℝ} (J : Site ↪ Site) (γ : 𝔖) {D : P → ℝ} {m : ℕ}

structure Shows (S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)) : Prop where
  rk {a b : Deg H} {s} : s ∈ Y.all.sec ↑(b - a) → Mx.rk (R.act a b s) = RamanujanBound.rank (S.act a b (Y.all.of (b - a) s))
  scalars {α β : Type} [Fintype α] [Fintype β] {a b : Deg H} {x : α → β → Subring.center Y.Ring} : (∀ i j, (x i j).1 ∈ Y.all.sec ↑(b - a)) →
    blockMatrixRank (fun i j => mx (R.act a b (x i j))) = blockMatrixRank fun i j => S.act a b (Y.all.of (b - a) (x i j))

variable {R} {S : RamanujanBound.GrMod (Y.all.deg H) (Spaces 𝕋.base.Cᵐᵒᵖ)}

end FormsAsCovers.Summit.Far.Tame
