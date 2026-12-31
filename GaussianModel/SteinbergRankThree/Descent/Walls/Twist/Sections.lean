import GaussianModel.SteinbergRankThree.Descent.Walls.Twist.NearWallFamilies
import GaussianModel.RankTwo.TameSystems.Sheaf.Span

namespace SteinbergRankThree.Descent.Walls.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Hulls RankTwoForms Pieces Filter Topology

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {a b ν L Λ x : ℝ}

noncomputable def extend : Sys (Fun K.k) →* Sys (Fun F.k) where
  toFun := e.change.toChange.sys
  map_one' := (sys_map e ⊤ ⊥).trans (by simp; rfl)
  map_mul' X Y := by
    obtain ⟨N, A, N', A', R, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
    let j := Fun.map e.emb
    rw [sys_mul n a n' a', sys_map, sys_map, sys_map, sys_mul (j.on n) (j.on a) (j.on n') (j.on a'), Hom.map_inf, Hom.map_sup]

variable {A B P Q : (Fun K.k).Sub Unit} {Y : (Fun F.k).Sub Unit} (u : K.S.V.Subsheaf A) (v : Gentle K.S B L) (le : A ≤ B)
  (h : K.S.SlopeBound (1, 0) A B ν) (hi : Y ≤ Fun.map e.emb B) (big : ν ≤ L)
include u v le h hi big

end SteinbergRankThree.Descent.Walls.Twist
