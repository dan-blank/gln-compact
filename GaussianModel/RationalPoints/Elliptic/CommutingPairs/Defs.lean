import GaussianModel.RationalPoints.Elliptic.CommutingPairs.OperatorRingPoints
import GaussianModel.RationalPoints.Elliptic.CommutingPairs.PairOfPoint
import GaussianModel.RationalPoints.Elliptic.CommutingPairs.PointsOnPowers
import GaussianModel.RationalPoints.Elliptic.Sites.Defs

noncomputable section
namespace GaussianFoundations.Points.Point
open Lin.Sub
variable {k : Type} [Field k] [Ground k] {ι : Type} [Finite ι] {L : Lin} [Module k L.M] [Linear k L] {P Q : Point k L}
  {x y : AddMonoid.End L.M} {X Y : L.Sub (Unit ⊕ Unit)} {E : M k → Submodule k (ι → k)}

omit [Ground k] in
private theorem exists_line (hx : IsGraph X x) (hy : IsGraph Y y) :
    ∃ A : L.Sub (Fin 4), (∀ v, v ∈ A ↔ ∃ w, v = ![w, x w, x (x w), y w]) ∧ ∀ C : Class L, C X → C Y → C A := by
  let f (a b : Fin 4) : Mat (Fin 4) (Unit ⊕ Unit) := .pull (Sum.elim (fun _ => a) fun _ => b)
  refine ⟨X.comap (f 0 1) ⊓ X.comap (f 1 2) ⊓ Y.comap (f 0 3), fun v => ?_, fun C _ _ => by in_class⟩
  simp +contextual [f, hx _, hy _, funext_iff, Fin.forall_fin_succ, and_assoc]

variable (k) in
def _root_.GaussianFoundations.Points.IsGraph.toEnd (h : IsGraph X x) : Module.End k L.M :=
  ⟨x.toAddHom, fun a v => ((h _).1 (X.smul_mem a ((h (Sum.elim (fun _ => v) fun _ => x v)).2 rfl))).symm⟩

open scoped IsMulCommutative in
variable (k) in
theorem exists_hasCoords (c : Commute x y) (e : y ^ 2 = x ^ 3 - x) (hx : IsGraph X x) (hy : IsGraph Y y) : ∃ P : Point k L, P.HasCoords x y := by
  let A := Algebra.adjoin k {hx.toEnd k, hy.toEnd k}
  have c : hx.toEnd k * hy.toEnd k = hy.toEnd k * hx.toEnd k := LinearMap.ext fun v => congr($c.eq v)
  have : IsMulCommutative A := Algebra.isMulCommutative_adjoin k (Set.pairwise_pair.2 fun _ => ⟨c, c.symm⟩)
  let z : Coords (Idx (M k)) A := ⟨1, fun _ => ⟨hx.toEnd k, Algebra.subset_adjoin (by simp)⟩, fun _ => ⟨hy.toEnd k, Algebra.subset_adjoin (by simp)⟩,
    fun _ => Subtype.ext (LinearMap.ext fun v => congr($e v)), fun _ => isCoprime_one_left⟩
  have m v : v ∈ z.point L.M line ↔ ∃ w, v = ![w, x w, x (x w), y w] := z.mem_line (j := ())
  obtain ⟨B, b, -⟩ := exists_line hx hy
  obtain ⟨P, f, p⟩ := LPoint.exists_toV (z.point L.M) ⊤ (by simp) fun _ => ⟨B, fun v => (m v).trans (b v).symm⟩
  have : P.Full := ⟨f⟩
  exact ⟨P.toPoint, fun v => by rw [← m, ← p]; rfl⟩

private theorem pencil_of_line {v} (m : v ∈ P line) : ![v 0, v 1] ∈ P pencil ∧ ![v 1, v 2] ∈ P pencil :=
  ⟨P.toL.toV.mem_pencil_iff.2 ⟨v, m, 0, fun_zero_mem (P line), by simp⟩, P.toL.toV.mem_pencil_iff.2 ⟨0, fun_zero_mem (P line), v, m, by simp⟩⟩

private theorem base_toV : P.toL.toV.base = ⊤ := by ext; simp

theorem exists_coords (s : ∀ w, ∃ v ∈ P pencil, v 0 = w) (i : ∀ v ∈ P pencil, v 0 = 0 → v = 0) : ∃ x y, P.HasCoords x y := by
  choose u m e using s
  choose a _ _ l _ using P.toL.toV.exists_quartic base_toV (x := (u · 1)) fun w => by
    rw [show ![w, u w 1] = u w by simp [funext_iff, e]]; exact m w
  have inj {v w} (m : v ∈ P line) (n : w ∈ P line) (e : v 0 = w 0) : v = w := by
    have h := pencil_of_line (sub_mem m n)
    have z := sub_eq_zero.2 e
    exact sub_eq_zero.1 (P.toL.toV.eq_zero_of_line (sub_mem m n) z (congrFun (i _ h.2 (congrFun (i _ h.1 z) 1)) 1))
  have add v w := congrFun (inj (l (v + w)) (add_mem (l v) (l w)) rfl)
  exact ⟨AddMonoidHom.mk' (u · 1) (add · · 1), AddMonoidHom.mk' a (add · · 3), fun v => ⟨fun m => ⟨v 0, inj m (l _) rfl⟩, fun ⟨w, e⟩ => e ▸ l w⟩⟩

private theorem onto_iff [Ranked L] : (∀ w, ∃ v ∈ P pencil, v 0 = w) ↔ ∀ v ∈ P pencil, v 0 = 0 → v = 0 := by
  let f : Mat (Fin 2) Unit := .pull fun _ => 0
  have r := rk_exact f (P pencil)
  rw [P.rk_eq .pencil 0, pencil, finrank_span_singleton (pencil_ne_zero _)] at r
  have : (P pencil).map f = ⊤ ↔ P pencil ⊓ ker f = ⊥ :=
    ⟨fun h => by simpa [h] using r, fun h => eq_of_le_of_rk_le le_top (by simpa [h] using r.ge)⟩
  simpa [eq_top_iff, eq_bot_iff, SetLike.le_def, f, funext_iff, (Equiv.funUnique Unit L.M).forall_congr_left, -top_le_iff, -le_bot_iff] using this

theorem exists_coords_of_inj [Ranked L] (i : ∀ v ∈ P pencil, v 0 = 0 → v = 0) : ∃ x y, P.HasCoords x y := exists_coords (onto_iff.2 i) i

namespace HasCoords

omit [Ground k] [Linear k L] in
theorem mem_line (h : P.HasCoords x y) {v} : v ∈ P line ↔ v 1 = x (v 0) ∧ v 2 = x (x (v 0)) ∧ v 3 = y (v 0) := by
  simp [h v, funext_iff, Fin.forall_fin_succ]

theorem mem_pencil (h : P.HasCoords x y) {v} : v ∈ P pencil ↔ v 1 = x (v 0) :=
  P.toL.toV.mem_pencil_iff.trans ⟨fun ⟨a, m, b, n, e, e'⟩ => by simp [← e, ← e', h.mem_line.1 m, h.mem_line.1 n],
    fun e => ⟨_, (h _).2 ⟨v 0, rfl⟩, 0, fun_zero_mem (P line), by simp [e]⟩⟩

private theorem rules (h : P.HasCoords x y) (w) : x (y w) = y (x w) ∧ y (y w) = x (x (x w)) - x w := by
  obtain ⟨a, b, c, m⟩ := P.toL.toV.exists_quartic base_toV (x := x) (fun _ => h.mem_pencil.2 rfl) w
  simp [h.mem_line] at m; grind

theorem commute (h : P.HasCoords x y) : Commute x y := AddMonoidHom.ext fun w => (h.rules w).1
theorem equation (h : P.HasCoords x y) : y ^ 2 = x ^ 3 - x := AddMonoidHom.ext fun w => (h.rules w).2

section
omit [Ground k] [Linear k L]

theorem line_mem (h : P.HasCoords x y) (hx : IsGraph X x) (hy : IsGraph Y y) (C : Class L) (cx : C X) (cy : C Y) : C (P line) := by
  obtain ⟨A, m, c⟩ := exists_line hx hy
  exact Lin.Sub.ext (fun v => (m v).trans (h v).symm) ▸ c C cx cy

end

theorem isOver [Ranked L] [Degrees L] (h : P.HasCoords x y) (hx : IsGraph X x) (hy : IsGraph Y y) (K : Class L) [K.HasScalars k] (kx : K X) (ky : K Y)
    (bx : Bdl X) (by' : Bdl Y) : P.Over K := ⟨mem (h.line_mem hx hy K kx ky), h.line_mem hx hy _ bx by'⟩

end HasCoords

variable (L) in
def const (p : M k) : Point k L := (LPoint.const L p).toPoint

@[simp] theorem const_zero : const L (0 : M k) = 0 := rfl
variable {W W' : L.Sub Unit}

private theorem splitsOn_base (c : IsCompl W W') : P.toL.base.SplitsOn W W' := by simp [SplitsOn, c.sup_eq_top]

theorem exists_window (c : IsCompl W W') (h : (P line).SplitsOn W W') (h' : (Q line).SplitsOn W W') :
    ∃ R : Point k L, ∀ {ι : Type} [Finite ι] (E : M k → Submodule k (ι → k)), R E = P E ⊓ W.pow ι ⊔ Q E ⊓ W'.pow ι := by
  obtain ⟨P', b, p⟩ := LPoint.exists_restrict (P := P.toL) c (splitsOn_base c) fun _ => h
  obtain ⟨Q', b', q⟩ := LPoint.exists_restrict (P := Q.toL) c.symm (splitsOn_base c.symm) fun _ => h'.symm
  obtain ⟨R, f, r⟩ := LPoint.exists_direct (P := P') (Q := Q') (by simpa [b, b'] using c.1)
  have : R.Full := ⟨by simp [f, b, b', c.sup_eq_top]⟩
  exact ⟨R.toPoint, by simp [r, p, q]⟩

end GaussianFoundations.Points.Point
