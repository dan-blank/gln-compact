import AbelianVarieties.PadicPeriodBound.JetGap.Ground
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthBasic
import AbcConjecture.Foundations.Places.Torsion.Determinant
import AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.Matrices.SmithNormalFormZMod

open Filter Topology Matrix Fintype NumberField
open scoped NNReal ENNReal
noncomputable section
namespace PeriodBoundJetGap
namespace Wi
open AbcFoundations HeightLimitLattices PP FiniteLengthSystem HeightLimitLattices.Gr

structure FiniteLengthInterval (M : Len.{0} ℤ) (ι : Type) [Fintype ι] where
  b : M.toPP.Sub ι
  O : M.toPP.Sub ι
  le : b ≤ O
  fin : M.rel O b ≠ ∞
  c : ℝ
  pos : 0 < c
namespace FiniteLengthInterval
variable {M : Len.{0} ℤ} {ι : Type} [Fintype ι] (w : FiniteLengthInterval M ι)
def L : Type := Set.Icc w.b w.O
instance : Lattice w.L := Set.Icc.lattice
instance : BoundedOrder w.L where
  top := ⟨w.O, w.le, le_rfl⟩
  le_top x := x.2.2
  bot := ⟨w.b, le_rfl, w.le⟩
  bot_le x := x.2.1
variable {w}
theorem ne_top {X Y : M.toPP.Sub ι} (h : X ≤ w.O) (h' : w.b ≤ Y) : M.rel X Y ≠ ∞ :=
  ne_top_of_le_ne_top w.fin ((M.rel_mono_left h _).trans (M.rel_anti_right _ h'))
def v (X : w.L) : ℝ := w.c * (M.rel X.1 w.b).toReal
theorem v_sub {X Y : w.L} (h : Y ≤ X) : v X = w.c * (M.rel X.1 Y.1).toReal + v Y := by
  rw [v, v, M.rel_add Y.2.1 h, ENNReal.toReal_add (ne_top X.2.2 Y.2.1) (ne_top Y.2.2 le_rfl), mul_add]
theorem to0 {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => w.c * (f n).toReal) atTop (𝓝 0) := by
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).const_mul w.c
@[reducible] def vl : ValLat w.L where
  val := v
  modular X Y := by
    rw [v_sub (le_sup_right : Y ≤ X ⊔ Y), v_sub (inf_le_left : X ⊓ Y ≤ X)]
    change w.c * (M.rel (X.1 ⊔ Y.1) Y.1).toReal + _ + _ = w.c * (M.rel X.1 (X.1 ⊓ Y.1)).toReal + _ + _
    rw [M.rel_sup_left, M.rel_inf]; ring
  strict X Y h := by
    rw [v_sub h.le]
    exact lt_add_of_pos_left _ (mul_pos w.pos (ENNReal.toReal_pos (fun e => h.not_ge (M.strict e)) (ne_top Y.2.2 X.2.1)))
  up a h _ := by
    obtain ⟨B, h₁, h₂⟩ := M.complete.up (fun n => (a n).1) h (ne_top_of_le_ne_top w.fin (iSup_le fun n =>
      (M.rel_mono_left (a n).2.2 _).trans (M.rel_anti_right _ (a 0).2.1)))
    have l : B ≤ w.O := M.strict (le_antisymm (ge_of_tendsto' h₂ fun n => M.rel_anti_right _ (a n).2.2) zero_le)
    refine ⟨⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩, fun n => M.strict (h₁ n), ?_⟩
    have := (to0 (w := w) h₂).const_sub (v (w := w) ⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩)
    rw [sub_zero] at this
    exact this.congr fun n => by rw [v_sub (X := ⟨B, (a 0).2.1.trans (M.strict (h₁ 0)), l⟩) (Y := a n) (M.strict (h₁ n))]; ring
  down a h _ := by
    obtain ⟨B, h₁, h₂⟩ := M.complete.down (fun n => (a n).1) h (ne_top_of_le_ne_top w.fin (iSup_le fun n =>
      (M.rel_mono_left (a 0).2.2 _).trans (M.rel_anti_right _ (a n).2.1)))
    have l : w.b ≤ B := M.strict (le_antisymm (ge_of_tendsto' h₂ fun n => M.rel_mono_left (a n).2.1 _) zero_le)
    refine ⟨⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩, fun n => M.strict (h₁ n), ?_⟩
    have := (to0 (w := w) h₂).add_const (v (w := w) ⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩)
    rw [zero_add] at this
    exact this.congr fun n => (v_sub (X := a n) (Y := ⟨B, l, (M.strict (h₁ 0)).trans (a 0).2.2⟩) (M.strict (h₁ n))).symm
instance : RkLat w.L := @RkLat.ofValLat _ _ _ vl (by change w.c * (M.rel w.b w.b).toReal = 0; simp [M.rel_self])
end FiniteLengthInterval

theorem map_add_le {R : Type} [CommRing R] {M : PP.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι R)
    (X : M.Sub ι) : X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [act_add]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

section
variable (A : Arith) (q : Nat.Primes) (d : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
abbrev oo := (A.pl q).T.o.pow ι
omit [Nonempty ι] in
theorem b_eq : (oo A q ι).map ((q.1 ^ d : ℤ) • (1 : Matrix ι ι ℤ)) = PlaceTorsion.win (A.pl q).T d ι := by
  have := Fact.mk q.2
  rw [A.ell q _ (PlaceTorsion.o_mem_C _) _ (pow_ne_zero _ (by exact_mod_cast q.2.ne_zero))]
  congr 2
  rw [padicValInt, Int.natAbs_pow, Int.natAbs_natCast, padicValNat.prime_pow]
variable {d} (hd : 0 < d)
variable {A q ι hd}
end
end Wi
end PeriodBoundJetGap
