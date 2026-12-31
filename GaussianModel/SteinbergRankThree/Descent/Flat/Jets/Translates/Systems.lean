import GaussianModel.SteinbergRankThree.Surface.Variety
import GaussianModel.SteinbergRankThree.Surface.Profile

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ε : ℝ}

namespace Surface.Var

variable {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {X Y : Sys Ω} {K : Set G}

variable (v) in
def shifted (g : G) (X : Sys Ω) : Sys Ω := X.map (v.act g).toPPoint

section
variable (x : X.Over v.const v.field) (g : G)
include x

theorem eventually_covers_shifted (e : 0 < ε) :
    ∀ᶠ g in 𝓝 1, Sys.Covers v.const ε (v.shifted g X) X ∧ Sys.Covers v.const ε X (v.shifted g X) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  have near {B B'} (b : exc N B = exc N A) (b' : exc N B' = exc N A) (h : dist B B' ≤ ε * exc N A) :
      Sys.Covers v.const ε (sys N B') (sys N B) := fun M m Λ l => by
    have f := Sys.mul_le_add_inf (M := M) n m.source l B B'
    have o {B} (b : exc N B = exc N A) := ((Sys.over_sys (F := ⊤)).2 ⟨n, trivial, p.trans_eq b.symm⟩).mul m
    grw [inf_le_right, excess_le_dist₂, dist_comm B', (o b).raw_eq_rank_mul_hull, (o b').raw_eq_rank_mul_hull] at f
    · simp only [Sys.rank_mul, Sys.rank_sys, b, b'] at f
      exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left h (mul_nonneg l m.pos.le)]) (mul_pos p m.pos)
    all_goals exact m.pos.le
  filter_upwards [(((continuous_const (y := A)).dist (v.act.continuous a)).tendsto' 1 0
    (by simp [v.act.one_apply a])).eventually_le_const (mul_pos e p)] with g h
  have s : v.shifted g (sys N A) = sys N (v.act g A) := (Sys.map_sys _ (v.const_le n) a).trans congr(sys $(v.act_const g n) _)
  have r : exc N (v.act g A) = exc N A := by rw [← Sys.rank_sys, ← Sys.rank_sys, ← s]; exact Sys.rank_map _ v.const_le x
  exact s ▸ ⟨near rfl r h, near r rfl (dist_comm A _ ▸ h)⟩

end

variable [IsRich Ω] [v.Pointed]

end Surface.Var
end SteinbergRankThree
