import GaussianModel.SteinbergRankThree.Descent.Flat.Ultraproduct.Representatives.Degrees

noncomputable section

namespace SteinbergRankThree.Descent.Base.Terms
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Variety Filter Topology

variable {G : HaarGroup} {B F : Base G} {𝓕 : Family F.V} {σ : Terms B F 𝓕} {X Y : ℕ → Sys F.Ω} {X' Y' : Sys B.Ω} {D : F.SurfaceClass}

theorem eq_zero_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [LorentzAxis E] {h a : E} (p : 0 < h ⬝ h) (o : h ⬝ a = 0)
    (l : 0 ≤ a ⬝ a) : a = 0 := by
  obtain ⟨h, t, o⟩ : ∃ h, Timelike h ∧ h ⬝ a = 0 := by
    obtain l | l := lt_or_gt_of_ne fun e : axis ⬝ h = 0 => p.not_ge (by rw [dot_self, e]; simp)
    exacts [⟨-h, ⟨by simpa, by simpa⟩, by simpa⟩, ⟨h, ⟨p, l⟩, o⟩]
  obtain ⟨C, c, k⟩ := t.exists_norm_le
  simpa using show ‖a‖ ^ 2 ≤ 0 by grw [k, o]; linarith [mul_nonneg c.le (mul_nonneg t.pos.le l)]

theorem Rep.dot_cls (h : σ.Rep X X') (k : σ.Rep Y Y') (x : B.V.Finite X') (y : B.V.Finite Y') : 𝓕.cls X ⬝ 𝓕.cls Y = B.V.cls X' ⬝ B.V.cls Y' := by
  have a := h.rational x
  have b := k.rational y
  have e := Family.vol_mul a b
  simp only [(h.mul k).vol_eq (a.mul b) (x.mul y), h.vol_eq a x, k.vol_eq b y, cls_mul x y, add_dot, dot_add, dot_comm (B.V.cls Y') (B.V.cls X')] at e
  linarith [Family.dot_cls a b]

variable (σ)

theorem exists_cl : ∃ j : B.SurfaceClass →L[ℝ] 𝓕.SequenceClass, (∀ a b, j a ⬝ j b = a ⬝ b) ∧ ∀ X X', σ.Rep X X' → B.V.Finite X' → j (B.V.cls X') = 𝓕.cls X := by
  choose! r h using fun X (x : B.V.Finite X) => σ.exists_rep x.over
  obtain ⟨j, a, b⟩ := B.V.exists_isometry (fun X => 𝓕.cls (r X)) fun X Y x y => (h X x).dot_cls (h Y y) x y
  obtain ⟨Z, _, z, p, -⟩ := B.V.exists_timelike
  replace z : B.V.Finite Z := .of_width z
  refine ⟨j, a, fun X X' k x => (b _ x).trans (sub_eq_zero.1 (eq_zero_of_orthogonal (p.trans_eq ((h Z z).dot_cls (h Z z) z z).symm) ?_ ?_))⟩
  · simp [(h Z z).dot_cls k z x, (h Z z).dot_cls (h _ x) z x]
  · simp [k.dot_cls k x x, k.dot_cls (h _ x) x x, (h _ x).dot_cls k x x, (h _ x).dot_cls (h _ x) x x]

@[irreducible] def cl : B.SurfaceClass →L[ℝ] 𝓕.SequenceClass := σ.exists_cl.choose

@[simp] theorem dot_cl (a b : B.SurfaceClass) : σ.cl a ⬝ σ.cl b = a ⬝ b := by unfold cl; exact σ.exists_cl.choose_spec.1 a b

end SteinbergRankThree.Descent.Base.Terms
