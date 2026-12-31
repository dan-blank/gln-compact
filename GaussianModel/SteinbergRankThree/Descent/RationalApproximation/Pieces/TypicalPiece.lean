import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Stage
import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Chain

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {a μ η v w Λ ε : ℝ}

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {N : (Fun F.k).Sub Unit} {A : (Fun K.k).Sub Unit} {M : Sys (Fun F.k)}

namespace Stage
variable {e} (s : Stage e M μ v w Λ ε)

theorem le_one : s.σ ≤ 1 := by
  obtain ⟨n, ⟨sub, le, -⟩, o⟩ := (s.term.and s.z.1.over).exists
  exact (mul_le_iff_le_one_left o.pos).1 (le.trans sub.rank_le)

def mono {μ' v' w' Λ' ε' : ℝ} (m : μ ≤ μ') (z : 0 ≤ Λ') (l : Λ' ≤ Λ) (hv : v' + (Λ - Λ') ≤ v) (hw : w' + (Λ - Λ') ≤ w) (le : ε ≤ ε') :
    Stage e M μ' v' w' Λ' ε' :=
  have price {X} (x : F.S.V.family.Over X) : F.S.V.family.hull X Λ ≤ F.S.V.family.hull X Λ' + (Λ - Λ') := by
    simpa only [hullOver_univ x z, hullOver_univ x (z.trans l)] using hullOver_le_add (s := .univ) x z l
  { s with
    z := ⟨s.z.1, by linarith [s.z.2]⟩
    r := ⟨s.r.1, s.r.2.trans m⟩
    hull_x := by nlinarith [s.hull_x, price s.x, s.le_one, s.pos]
    hull_z := by linarith [s.hull_z, price s.z.1.over]
    term := s.term.mono fun n ⟨a, b, t, E, c, d, h⟩ => ⟨a, b, t, E, c, d, h.trans (mul_le_mul_of_nonneg_right le (Sys.rank_nonneg _))⟩ }

end Stage
end SteinbergRankThree.Descent.Pieces
