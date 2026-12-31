import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Main
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.SmallDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Inner

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)

variable {B : Ground} {P : Type} [Limit.Divisors P] {d m : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : Y.C →ₒ B.E}
  {R : Inner Y H A} {R' : Inner Y' H A} {c : B.Cell tripleUltrafilter} {a u v : Deg H} {ω : ℝ}

theorem Poles.rk_on {p : R.Poles h} {y s} (k : p.Mem v y) (j : Joins a (a + u) s) (l : Joins (a + v) (a + v + u) s) : Mx.rk (R.on c m (a + v) (a + v + u) s) = Mx.rk (R.on c m a (a + u) s) := by
  have x := Poles.joins k j.1; have z := Poles.joins k j.2
  obtain ⟨⟨V, mv, -, right⟩, W, mw, left, -⟩ := And.intro (p.inv k j.1) (p.inv k j.2)
  rw [add_right_comm a v u] at l ⊢
  have comm : (R.act (a + v) _ s * R.act a _ fun _ => y) = (R.act (a + u) (a + u + v) fun _ => y) * R.act a _ s := by
    rw [R.mul x l, R.mul j z]; exact congrArg _ (funext fun q => Subring.mem_center_iff.1 y.2 _)
  have rank a b : Mx.rk (R.on c m a b s) = Mx.rk (R.see c m (R.act a b s)) := (Weak.Action.rk_map R.hide _).symm
  rw [rank, rank]
  refine le_antisymm ?_ ?_
  · have e : R.act (a + v) (a + u + v) s = (R.act (a + u) (a + u + v) fun _ => y) * R.act a (a + u) s * V := by rw [← comm, Matrix.mul_assoc, right, R.mul (.one l.1) l, mul_one]
    grw [e, see_matrix_mul c m (mul_mem (act_mem (h := h) z) (act_mem j)) mv, Mx.rk_mul_le_left, see_matrix_mul c m (act_mem (h := h) z) (act_mem j), Mx.rk_mul_le_right]
  have e : R.act a (a + u) s = W * (R.act (a + v) (a + u + v) s * R.act a (a + v) fun _ => y) := by rw [comm, ← Matrix.mul_assoc, left, R.mul j (.one j.2), one_mul]
  grw [e, see_matrix_mul c m mw (mul_mem (act_mem l) (act_mem x)), Mx.rk_mul_le_right, see_matrix_mul c m (act_mem (h := h) l) (act_mem x), Mx.rk_mul_le_left]

theorem Poles.length_add {p : R.Poles h} {y} (k : p.Mem v y) (c : B.Cell tripleUltrafilter) (cv : Cvx a) : R.length (a + v) = R.length a := by
  have len {a : Deg H} (p : Cvx a) : Mx.rk (R.on c 0 a a 1) = R.length a := (R.reach_module h c 0 (s := 1) (.one p)).symm.trans (Summit.Model.reach_one.trans (R.dim_module h c 0 p))
  have := Poles.rk_on (c := c) (m := 0) (a := a) (u := 0) (s := 1) k (by rw [add_zero]; exact .one cv) (by rw [add_zero]; exact .one (cv.add (p.isConvex k)))
  rwa [add_zero, add_zero, len cv, len (cv.add (p.isConvex k))] at this

theorem _root_.FormsAsCovers.Summit.Prime.CellChoice.plain_of (O : CellChoice f c) (mem : ∀ x, f x ∈ B.consts) (V : c.Cover) (m) : letI : Consts Y.C (Op (V.cell.Λ m).L) := O.consts m; V.cell.IsEven f m := by
  obtain ⟨i, k⟩ := V.cell.exists_even m mem
  have ext {K : Type} [OpField K] (i j : Consts Y.C K) (e : ∀ x, (letI := i; emb Y.C K x) = emb Y.C K x) : i = j := by cases i; cases j; congr; exact DFunLike.ext _ _ e
  have old x := let _ := O.consts m; O.V.isEven (O.plain m) x ⟨_, B.mem_seqs.2 fun _ => B.le (mem x)⟩ rfl
  have new x := letI : Consts Y.C (Op (c.Λ m).L) := i; V.isEven k x ⟨_, B.mem_seqs.2 fun _ => B.le (mem x)⟩ rfl
  obtain rfl : i = O.consts m := ext _ _ fun x => sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (ev : Op (c.Λ m).L →+* _) _).symm.trans
    (norm_eq_zero.2 ((map_sub ..).trans (sub_eq_zero.2 ((new x).symm.trans (old x)))))))
  exact k

end FormsAsCovers.Summit.Prime.Inner
