import GaussianModel.RationalPoints.Elliptic.Sites.Basic
import GaussianModel.RationalPoints.Elliptic.GroupLaw.Defs
import GaussianModel.RationalPoints.Elliptic.Algebra.FibreRanks

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub
variable {k k' : Type} [Field k] [Ground k] [Field k'] [Ground k'] {L : Lin} [Module k L.M] [Linear k L] [Module k' L.M] [Linear k' L]
  {α X X' : Type} [Variety k X] [Variety k' X'] {φ ψ : X → M k} {φ' ψ' : X' → M k'}

def addLine (A B : L.Sub (Fin 4)) : L.Sub (Fin 4) :=
  let T := (A.tens A).tens (B.tens B)
  (T.prod T).map ((exists_addLaws.choose 0).comp .fst + (exists_addLaws.choose 1).comp .snd)

def negLine (A : L.Sub (Fin 4)) : L.Sub (Fin 4) :=
  A.comap (.of (fun v => ![v 0, v 1, v 2, -v 3]) fun g x i => by fin_cases i <;> simp)

namespace LPoint
variable (P : LPoint X L) (P' : LPoint X' L)

theorem line_add (h : Morphism φ) (h' : Morphism ψ) : (P fun p => line (φ p + ψ p)) = addLine (P fun p => line (φ p)) (P fun p => line (ψ p)) := by
  have a := h.pull .line
  have b := h'.pull .line
  have T := (a.tensor a).tensor (b.tensor b)
  rw [addLine, ← P.tensor_eq a a, ← P.tensor_eq b b, ← P.tensor_eq (a.tensor a) (b.tensor b), ← P.apply_submoduleDirectSum_eq_prod T T, ← scalarMap_toK_eq_map (k := k)]
  refine P.image _ (T.subbundle_directSum T) ((h.add h').pull .line) fun p => SetLike.ext fun v => ?_
  rw [exists_addLaws.choose_spec, Submodule.mem_span_range_iff_exists_fun]
  simp only [line, tensor_span_singleton, Submodule.mem_map, mem_submoduleDirectSum, Submodule.mem_span_singleton, actₗ_apply, act_toK, Mat.add_app, Mat.comp_app,
    Mat.pull_app, Fin.sum_univ_two]
  simp only [← act_toK (k := k), ← act_smul]
  exact ⟨fun ⟨x, ⟨⟨a, ha⟩, b, hb⟩, e⟩ => ⟨![a, b], by rwa [← ha, ← hb] at e⟩, fun ⟨c, e⟩ => ⟨Sum.elim _ _, ⟨⟨c 0, rfl⟩, c 1, rfl⟩, e⟩⟩

theorem mem_line_turn (h : Morphism φ) {v} :
    v ∈ P (fun p => line (M.turn (φ p))) ↔ ![v 0, -v 1, v 2, -((Ground.i : k) • v 3)] ∈ P fun p => line (φ p) := by
  have i {V : Type} [AddCommGroup V] [Module k V] (v : V) : (Ground.i : k) • (Ground.i : k) • v = -v := by simp [smul_smul, ← sq, Ground.i_sq]
  have e {V : Type} (v : Fin 4 → V) : ![v 0, v 1, v 2, v 3] = v := FinVec.etaExpand_eq v
  let f (c : k) : Matrix (Fin 4) (Fin 4) k := scalarMatrixOf k (fun v => ![v 0, -v 1, v 2, c • v 3]) fun g x i => by fin_cases i <;> simp
  refine ⟨fun m => ?_, fun m => ?_⟩
  · simpa [f] using P.le_scalarComap (f (-Ground.i)) (h.turn.pull .line) (h.pull .line)
      (fun p v m => M.mem_line_turn.2 (by simpa [f, ← mul_assoc, ← sq, Ground.i_sq, e] using m)) m
  · simpa [f, i, e] using P.le_scalarComap (f Ground.i) (h.pull .line) (h.turn.pull .line) (fun p v m => by simpa [f] using M.mem_line_turn.1 m) m

theorem line_neg (h : Morphism φ) : (P fun p => line (-φ p)) = negLine (P fun p => line (φ p)) := by
  ext v
  simp only [← M.turn_turn]
  rw [P.mem_line_turn h.turn, P.mem_line_turn h]; simp [negLine, smul_smul, ← sq, Ground.i_sq]

structure Agree (φ : X → M k) (φ' : X' → M k') : Prop where
  left : Morphism φ
  right : Morphism φ'
  eq : (P fun p => line (φ p)) = P' fun p => line (φ' p)

namespace Agree
variable {P P'}

theorem add (h : P.Agree P' φ φ') (h' : P.Agree P' ψ ψ') : P.Agree P' (fun p => φ p + ψ p) fun p => φ' p + ψ' p :=
  ⟨h.1.add h'.1, h.2.add h'.2, by rw [P.line_add h.1 h'.1, P'.line_add h.2 h'.2, h.eq, h'.eq]⟩

theorem neg (h : P.Agree P' φ φ') : P.Agree P' (fun p => -φ p) fun p => -φ' p := ⟨h.1.neg, h.2.neg, by rw [P.line_neg h.1, P'.line_neg h.2, h.eq]⟩

theorem sub (h : P.Agree P' φ φ') (h' : P.Agree P' ψ ψ') : P.Agree P' (fun p => φ p - ψ p) fun p => φ' p - ψ' p := by
  simpa [sub_eq_add_neg] using h.add h'.neg

theorem zsmul (h : P.Agree P' φ φ') (n : ℤ) : P.Agree P' (fun p => n • φ p) fun p => n • φ' p := by
  induction n with
  | zero => simpa using h.sub h
  | succ n e => simpa only [add_smul, one_smul] using e.add h
  | pred n e => simpa only [sub_smul, one_smul] using e.sub h

variable (i : ∀ v : L.M, (Ground.i : k) • v = (Ground.i : k') • v)
include i

end Agree

end LPoint
end GaussianFoundations.Points
