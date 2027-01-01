import GaussianModel.Foundations.Lines.ConcreteLines.Field
import GaussianModel.Foundations.Lines.Frobenius.MainResults
import GaussianModel.Foundations.Galois.Main

noncomputable section
namespace GaussianFoundations.Lines
open Galois Function Model Polynomial
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A : Flags Ω} {q : ℝ} {p n : ℕ}

theorem Line.Models.rescaled {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω} [∀ i, Nontrivial (E i).Sub] {r : N}
    {B : Line (Model E) r} (h : B.Models A) (hq : 0 < q) : (B.rescale q hq).Models (A.rescale q) := ⟨fun k => (h.tripod k).rescale q hq⟩

namespace Flags
variable [A.IsLine]

theorem IsGraph.box_affine {b c z w : A.Point} {L} (g : IsGraph (A.about b.step c.step) A L) (n : b ≠ c) :
    Box L w.step z.step ↔ w = (c - b) * z + b :=
  .trans ⟨fun x => ⟨L, g, x⟩, fun ⟨_, g', x⟩ => g'.unique (isLine_about n).tripod IsLine.tripod g ▸ x⟩ (affine_iff n)

theorem IsGraph.about_points {b c z z' w w' : A.Point} {L} (g : IsGraph (A.about b.step c.step) A L) (n : b ≠ c) (hw : w ≠ w') (hz : z ≠ z')
    (x : Box L w.step z.step) (x' : Box L w'.step z'.step) : IsGraph (A.about w.step w'.step) (A.about z.step z'.step) L := by
  obtain ⟨B, h⟩ := A.exists_row
  have k : (0 : Fin 8) ≠ 1 := by decide
  have d := (((h.about_point n).tripod 0).isGraph_iff (h.tripod 1) (by simp)).2 g
  exact (((h.about_point hw).tripod 0).isGraph_iff ((h.about_point hz).tripod 1) (by simp)).1 <|
    Line.isGraph_about d ((B.aboutEquiv ..).injective.ne (h.point.injective.ne hw)) (h.point.injective.ne hz)
      ((h.box_iff h k).2 x) ((h.box_iff h k).2 x')

theorem IsGraph.frobenius_of_infinite [Infinite A.Point] {L} (g : IsGraph (A.rescale q) A L) (one : 1 < q) :
    ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n ∧ ∀ z : A.Point, Box L (fun c => (z ^ p ^ n).step (c / q)) z.step := by
  obtain ⟨B, h⟩ := A.exists_row
  have := h.point.infinite_iff.1 ‹_›
  obtain ⟨e, he⟩ := h.exists_ringEquiv
  have d := (((h.rescaled (one_pos.trans one)).tripod 0).isGraph_iff (h.tripod 1) (by simp)).2 g
  obtain ⟨p, n, hp, c, hq, b⟩ := B.frobenius one d.symm
  refine ⟨p, n, hp, (e.toRingHom.charP_iff_charP p).2 c, hq, fun z => ((h.leg 0).box_iff (h.leg 1) (by simp)).1 fun u v => ?_⟩
  have := b (e z) v u
  rwa [← map_pow, he, h.step_point, h.step_point, add_comm, sup_comm] at this

theorem IsGraph.frobenius {L} (g : IsGraph (A.rescale q) A L) (one : 1 < q) :
    ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n ∧ ∀ z : A.Point, Box L (fun c => (z ^ p ^ n).step (c / q)) z.step := by
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  have := d.infinite
  have g' := (isGraph_map j).2 g
  obtain ⟨p, n, hp, c, hq, b⟩ := IsGraph.frobenius_of_infinite (A := A.map j) (q := q) g' one
  refine ⟨p, n, hp, ((A.incl j).charP_iff_charP p).2 c, hq, fun z => (box_map j).1 ?_⟩
  have := b (A.incl j z)
  simp only [← map_pow] at this; simp only [incl_apply] at this
  exact this

theorem hasGraph_of_charP (hp : p.Prime) (c : CharP A.Point p) (e : q = p ^ n) : HasGraph A (A.rescale q) := by
  have hq : 0 < q := e ▸ pow_pos (mod_cast hp.pos) n
  obtain ⟨Ω', _, _, j, d⟩ := A.exists_descends_self
  obtain ⟨B, h⟩ := (A.map j).exists_row
  have := h.closed d
  have := ((h.exists_ringEquiv.choose.toRingHom.comp (A.incl j)).charP_iff_charP p).1 c
  exact (hasGraph_map j IsLine.tripod (IsLine.tripod.rescale hq)).1 ((h.hasGraph_iff (h.rescaled hq)).1 (B.hasGraph_of_charP hp hq e))

theorem HasGraph.charP (h : HasGraph A (A.rescale q)) (one : 1 < q) : ∃ p n : ℕ, p.Prime ∧ CharP A.Point p ∧ q = p ^ n := by
  have := A.isLine_rescale (one_pos.trans one)
  obtain ⟨L, g⟩ := h.symm
  obtain ⟨p, n, hp, c, e, -⟩ := g.frobenius one
  exact ⟨p, n, hp, c, e⟩

end Flags
end GaussianFoundations.Lines
