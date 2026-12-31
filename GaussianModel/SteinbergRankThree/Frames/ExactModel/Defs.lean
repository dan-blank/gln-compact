import GaussianModel.SteinbergRankThree.Frames.Model
import GaussianModel.SteinbergRankThree.Surface.NearlyRational
import GaussianModel.SteinbergRankThree.Surface.RationalFrames.Grids
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable [Datum] {Z : Flow} {K Ω : Lin} [Tensor K] [Complete K] [Tensor Ω] [Complete Ω] [IsRich Ω] {W : Weil Z} {σ : Action Z K}
  {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P}

structure NearModel (W : Weil Z) (σ : Action Z K) (v : S.Var) extends v.RationalField W.pairs where
  emb : SitedFieldEmbedding K Ω
  const_eq : const = emb.range
  act_emb {ι : Type} [Finite ι] (φ) (X : K.Sub ι) : act φ (emb X) = emb (σ φ.1.1 X)
  scaling_eq (φ) : scaling φ = SteinbergRankThree.scaling φ.1
  act_translate {g : 𝔾} {φ : W.pairs} : φ.1 = (1, g.1) → ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, field X → act φ X = v.act g X
  near : toRationalField.NearFrames
  cm : CMPoint →[𝔾] P
  separates {y : CMPoint} {g : 𝔾} : g • y ≠ y → ∀ T ∈ S.frames, ∀ᶠ α in thin 𝔾, T.K (cm y) α ⊔ T.K (cm (g • y)) α = T.space
  grids : S.HasGrids cm
  dense_G (y : CMPoint) : ∃ᶠ x in S.generic, ∃ g : G, x = (G.toGt g : 𝔾) • cm y
  moves {y y'} (φ : W.pairs) : W.Moves φ y y' → toRationalField.Moves φ (cm y) (cm y')

end SteinbergRankThree
