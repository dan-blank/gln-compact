import Mathlib
import AnabelianGeometry.Foundations.Curves.CoefficientDeterminant.CoefficientMap

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace Cv

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω}

theorem eq_of_rel_monotone_of_range_eq {α : Type} (r : α → α → Prop) [IsStrictTotalOrder α r] {m : ℕ}
    (u w : Fin m → α) (hu : ∀ i i', i < i' → r (u i) (u i'))
    (hw : ∀ i i', i < i' → r (w i) (w i')) (hr : Set.range u = Set.range w) : u = w := by
  letI := linearOrderOfSTO r
  exact (StrictMono.range_inj (f := u) (g := w) (fun a b h => hu a b h) (fun a b h => hw a b h)).1 hr

theorem monotone_enumeration_rows_eq (Φ : C.Frm) {A B' : C.Dv} {m : ℕ} (e e' : Fin m ≃ C.I A B')
    (he : Φ.Mono (fun i => (e i).1)) (he' : Φ.Mono (fun i => (e' i).1)) :
    (fun i => (e i).1) = (fun i => (e' i).1) := by
  haveI := Φ.isStrictTotalOrder_frame_lex
  refine eq_of_rel_monotone_of_range_eq Φ.lex _ _ he he' ?_
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨e'.symm (e i), by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨e.symm (e' i), by simp⟩

theorem mat_basis (hc : C.HasLaurentCoefficients) (Φ : C.Frm) {B' : C.Dv} {n : ℕ}
    (f f' : Module.Basis (Fin n) Ω (B.LSp B')) (rows : Fin n → C.CurvePlace₂ × ℤ) :
    (Φ.mat rows fun j => (f' j : C.F)) = (Φ.mat rows fun j => (f j : C.F)) * f.toMatrix f' := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Frm.mat, Matrix.of_apply, Module.Basis.toMatrix_apply]
  conv_lhs => rw [← f.sum_repr (f' j)]
  rw [laurentCoeff_sum_smul₃ hc Φ f (rows i)]

end Cv

end PadicSections.G.ThetaVarieties
