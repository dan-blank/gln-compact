import GaussianModel.MaassForms.Line.Interpolation.Defs
import GaussianModel.MaassForms.Line.Interpolation.CellLists

noncomputable section
namespace Maass.Frame
open GaussianFoundations Finset Filter Line
variable {k : Lin} [Tensor k] {G : HaarGroup} {P : Type} [MulAction G P] [LocallyFree G P] {T : Frame k G P} {α : Profile G}
  {l l' : Filter P} {A A' : P → k.Sub Unit} {a δ δ' : ℝ} {S Y : k.Sub Unit} {n : ℕ} {x : ℕ → P}

namespace Interpolates
variable (h : T.Interpolates α l A a δ S)
include h

theorem rk_pos : 0 < T.unit * T.width := mul_pos T.unit_pos h.pos

theorem mono (m : l' ≤ l) (d : δ ≤ δ') : T.Interpolates α l' A a δ' S :=
  have := T.unit_pos; have := h.pos; have := α.mass_nonneg
  ⟨m.trans h.far, h.pos, h.multiple, h.le, le_trans (by gcongr) h.le_rk, (h.follows.filter_mono m).mono fun _ f => ⟨f.1, f.2.1, f.2.2.trans (by gcongr)⟩⟩

theorem near {a' ε : ℝ} (r : a' ≤ a + ε) (e : ∀ᶠ x in l, On T.sitesᶜ (A' x) ∧ rk (A' x) = a' ∧ exc (A x) (A' x) ≤ ε) :
    T.Interpolates α l A' a' (δ + ε) S := by
  refine ⟨h.far, h.pos, h.multiple, h.le, le_trans (mul_le_mul_of_nonneg_right (by linarith) h.rk_pos.le) h.le_rk, ?_⟩
  filter_upwards [h.follows, e] with x f e
  exact ⟨e.1, e.2.1, by linarith [excess_mark_le₂ T (α.about x) h.le f.1 e.1, f.2.2, congr(T.unit * $(Divisor.mass_about α x) * exc (A x) (A' x)),
    mul_le_mul_of_nonneg_left e.2.2 (mul_nonneg T.unit_pos.le α.mass_nonneg)]⟩

theorem map {k' : Lin} [Tensor k'] (j : Galois.SitedFieldEmbedding k k') : (T.map j).Interpolates α l (fun x => j (A x)) a δ (j S) :=
  ⟨h.far, h.pos, h.multiple, by simpa using h.le, by simpa using h.le_rk, h.follows.mono fun x f =>
    ⟨j.on f.1, by simpa using f.2.1, by simpa using (j.excess_hom_eq _ _).trans_le f.2.2⟩⟩

end Interpolates

end Maass.Frame
