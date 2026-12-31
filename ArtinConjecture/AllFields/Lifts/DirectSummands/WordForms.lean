import ArtinConjecture.AllFields.Lifts.WordAlgebra.Algebra
noncomputable section
namespace ArtinAllFields.GaloisLifts.DirectSummands
open ArtinSoluble ArtinSoluble.CA IsLocalRing WordAlgebraLifts Polynomial
variable {B R R' D D' κ α α' β : Type} [CommRing B] [CommRing R] [CommRing R'] [CommRing D] [CommRing D'] [Field κ]
  (M : WordAlgebraLifts.Mod B α β) (e : FreeAlgebra B α) (ψ : B →+* D) (u : FreeMonoid α → D)

structure IsForm : Prop where
  kills : ∀ f, M.act f = 0 → form ψ u f = 0
  one : u 1 = 1
  mul : ∀ f f', form ψ u (f * e * f') = form ψ u f * form ψ u f'

def Sees : Prop := ∃ a b, IsUnit (form ψ u (a * e * b))

variable {M e ψ u} {f f' P P' : FreeAlgebra B α} {j : ℤ} {I I' : Ideal B} {M' : WordAlgebraLifts.Mod R α β}

theorem form_smul (c : B) (f) : form ψ u (c • f) = ψ c * form ψ u f := LinearMap.map_smulₛₗ ..

theorem form_comp (t : D →+* D') (f) : form (t.comp ψ) (t ∘ u) f = t (form ψ u f) := by
  induction f using mon_ind with
  | of c w => simp only [form_smul, form_mon, map_mul]; rfl
  | add f f' a b => simp only [map_add, a, b]

theorem Sees.of (h : IsUnit (form ψ u P)) : Sees P ψ u := ⟨1, 1, by rwa [one_mul, mul_one]⟩

theorem Sees.map (h : Sees P ψ u) (t : D →+* D') : Sees P (t.comp ψ) (t ∘ u) := h.imp fun _ => .imp fun _ h => by rw [form_comp]; exact h.map t

namespace IsForm

variable (h : IsForm M e ψ u)
include h

theorem map (t : D →+* D') : IsForm M e (t.comp ψ) (t ∘ u) :=
  ⟨fun f z => by rw [form_comp, h.kills f z, map_zero], by simp [h.one], fun _ _ => by simp only [form_comp, h.mul, map_mul]⟩

theorem congr (q : M.act f = M.act f') : form ψ u f = form ψ u f' := by
  rw [← sub_eq_zero, ← map_sub] at q ⊢; exact h.kills _ q

theorem left (q : M.act P * M.act e = M.act P) (f) : form ψ u (P * f) = form ψ u P * form ψ u f := by
  rw [← h.mul]; exact h.congr (by simp only [map_mul, q])

theorem right (q : M.act e * M.act P = M.act P) (f) : form ψ u (f * P) = form ψ u f * form ψ u P := by
  rw [← h.mul]; exact h.congr (by simp only [map_mul, mul_assoc, q])

theorem val (l : M.Line j (M.act P) I) (s : IsUnit (form ψ u P)) (a : M.act P * M.act e = M.act P) (b : M.act e * M.act P = M.act P) {r : B}
    (v : Val (M.act P) (M.act f) r) : ψ r = form ψ u f := by
  have one : form ψ u P = 1 := s.mul_left_cancel (by rw [← h.left a, mul_one]; exact h.congr (by rw [map_mul, l.idem]))
  have := h.congr (f := P * f * P) (f' := r • P) (by rw [map_mul, map_mul, map_smul]; exact v)
  simpa only [h.right b, h.left a, form_smul, one, one_mul, mul_one] using this.symm

end IsForm

end ArtinAllFields.GaloisLifts.DirectSummands
