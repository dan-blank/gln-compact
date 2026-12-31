import GaussianModel.MaassForms.TwoLegs.Theta.Sections
import GaussianModel.MaassForms.Line.Defs
import GaussianModel.MaassForms.Line.Values.Count
import GaussianModel.MaassForms.Line.Interpolation.Existence

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Line Adelic Descent

variable {ℓ : ℕ} [Fact ℓ.Prime] {L k : Lin} [World L] [Tensor k] {δ ε M M' s s' c : ℝ} {μ μ' : Plane ℓ → L.Sub Unit} {R : Set Site}
  {C : Curve k (Shift ℓ) (Plane ℓ)} {emb : SitedFieldEmbedding L k} {O O' : ℝ → Set (Plane ℓ)} {B B' : Set (Plane ℓ)} {α : Profile (Shift ℓ)} {n : ℕ}

def Thin (O : ℝ → Set (Plane ℓ)) (s ε : ℝ) : Set (Profile (Shift ℓ)) := {α | ∀ x, α (shift x) ≠ 0 → x ∈ O ε ∧ α (shift x) ≤ ε * s}

theorem thin_mem (h : ∀ ε > 0, O ε ∈ 𝓝 0) (p : 0 < s) (e : 0 < ε) : ∀ᶠ α in thin (Shift ℓ), α ∈ Thin O s ε := by
  filter_upwards [thin_le (mul_pos e p), thin_support (G := Shift ℓ) (h ε e)] with α a b x n using ⟨b (subset_tsupport _ n), a _⟩

def modulusOf (h : ∀ ε > 0, O ε ∈ 𝓝 (0 : Plane ℓ)) (p : 0 < s) : Modulus (Shift ℓ) := ⟨fun ε => Thin O s (ε / 9), fun _ => thin_mem h p (by positivity)⟩

namespace IsTheta
variable {A : Plane ℓ → k.Sub Unit} (h : IsTheta C emb μ M s c R O B A)
include h

theorem hasSections (m : 0 < M) (p : 0 < s') (l : s' ≤ s) : HasSections C .univ A (1 / 2) (s * M) (modulusOf h.nhds p) := by
  have f : ∀ᶠ v in farIn (Shift ℓ) .univ, v ∈ B := by simpa [farIn, far_plane] using h.far
  refine ⟨f.mono h.rk_eq, ⟨R, h.countable, f.mono h.on⟩, (eventually_gt_atTop (s * M)).mono fun w g η e => ?_⟩
  obtain ⟨T, t, w, d, S, le, r, -, follows⟩ := h.sections w g
  have u := T.unit_pos; have q := mul_pos (p.trans_le l) m
  refine ⟨T, t, w, f.mono fun v i => On.compl (h.on v i) d.symm, S, le, le_trans (mul_le_mul_of_nonneg_left ?_ u.le) r, fun ε z α a => f.mono fun v i => ?_⟩
  · nlinarith [mul_nonneg q.le (sq_nonneg c)]
  grw [follows (ε / 9) (by positivity) α (fun x n => (a x n).imp_right fun b => by grw [b, l]) v i]
  linarith [mul_nonneg (mul_pos u e).le α.mass_nonneg]

theorem le_count [Complete k] [IsRich k] (e : 0 < ε) (a : α ∈ Thin O s ε) (p : 0 ≤ s * M) (w : s * M < n * α.mass) (x : Fin n ⊕ Fin n → Plane ℓ) (i : ∀ i, x i ∈ B) :
    (1 / 2 - 18 * ε) * (n * α.mass) - s * M ≤ Line.count C (.range fun i => (α.about (x i), A (x i))) (n * α.mass) := by
  obtain ⟨T, t, w, d, S, le, r, -, follows⟩ := h.sections _ w
  refine le_of_mul_le_mul_left (le_trans ?_ (w ▸ Line.le_count t (fun j => On.compl (h.on _ (i j)) d.symm) le)) T.unit_pos
  grw [sum_le_card_nsmul _ _ _ fun j _ => follows ε e α a _ (i j), ← r]
  have q := mul_nonneg T.unit_pos.le p
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
  linarith [mul_nonneg q (sq_nonneg c)]

end IsTheta

variable {I : Type} [Countable I] (𝒲 : Ultrafilter I) {A A' : I → Plane ℓ → k.Sub Unit}

variable [Complete k] [IsRich k]

end Maass.Legs.Theta
