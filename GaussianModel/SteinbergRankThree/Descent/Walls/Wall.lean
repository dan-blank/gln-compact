import GaussianModel.SteinbergRankThree.Descent.Walls.Defs

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf

variable {K F : RankTwoForms.Ground} (e : K.Hom F)

namespace Walls

variable (K) in
structure Piece where
  (lower upper : (Fun K.k).Sub Unit)
  slope : ℝ
  lower_mem : K.S.V.Subsheaf lower
  upper_mem : K.S.V.Subsheaf upper
  le : lower ≤ upper
  bound : K.S.SlopeBound (1, 0) lower upper slope

inductive Filters : (Fun K.k).Sub Unit → (Fun K.k).Sub Unit → Multiset (Piece K) → Prop
  | single (p : Piece K) : Filters p.lower p.upper {p}
  | add {A B C l m} : Filters A B l → Filters B C m → Filters A C (l + m)

noncomputable def Piece.part (Y : (Fun F.k).Sub Unit) (p : Piece K) : ℝ := rk (Y ⊓ Fun.map e.emb p.upper) - rk (Y ⊓ Fun.map e.emb p.lower)

noncomputable def total (Y : (Fun F.k).Sub Unit) (l : Multiset (Piece K)) (f : ℝ → ℝ) : ℝ := (l.map fun p => p.part e Y * f p.slope).sum

end Walls

end SteinbergRankThree.Descent
