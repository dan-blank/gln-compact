import GaussianModel.SteinbergRankThree.Picard.Minors.Triangulation.Basic
import GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.DomainImages

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function

variable [Datum] {ι ι' : Type} [Fintype ι] [Fintype ι'] {f g F : (ι → Hs) → ℝ} {v : Corner ι}

def Corner.star (v : Corner ι) : Set (ι → Hs) := {z | v.Sees (pos ∘ z)}

@[fun_prop] def Trop (f : (ι → Hs) → ℝ) : Prop := ∀ R, ∃ F, IsPiecewiseLinear F ∧ ∀ z ∈ region (ι → Hs) R, f z = F (pos ∘ z)

omit [Fintype ι] [Fintype ι'] in
theorem IsPiecewiseLinear.exists_moved {F : Pt ι → ℝ} (h : IsPiecewiseLinear F) (γ : ι → GL (Fin 3) ℚ_[ℓ]) (e : ι → ι') :
    ∃ F', IsPiecewiseLinear F' ∧ ∀ z : ι' → Hs, F (pos ∘ (γ • (z ∘ e))) = F' (pos ∘ z) := by
  induction h with
  | one => exact ⟨_, .one, fun _ => rfl⟩
  | coord i u => exact ⟨_, .coord (e i) ((γ i)⁻¹ • u), fun z => by simpa using hat_smul (γ i) ((γ i)⁻¹ • u) (z (e i))⟩
  | smul c _ h => exact let ⟨_, a, d⟩ := h; ⟨_, a.smul c, by simp [d]⟩
  | add _ _ h k => exact let ⟨_, a, c⟩ := h; let ⟨_, b, d⟩ := k; ⟨_, a.add b, by simp [c, d]⟩
  | sup _ _ h k => exact let ⟨_, a, c⟩ := h; let ⟨_, b, d⟩ := k; ⟨_, a.sup b, by simp [c, d]⟩

namespace Trop

@[fun_prop] protected theorem const (c : ℚ) : Trop fun _ : ι → Hs => c := fun _ => ⟨_, .smul c .one, by simp⟩

@[fun_prop] protected theorem zero : Trop fun _ : ι → Hs => 0 := by simpa using Trop.const (ι := ι) 0

@[fun_prop] protected theorem smul (h : Trop f) (c : ℚ) : Trop fun z => c * f z := fun R =>
  let ⟨_, a, e⟩ := h R; ⟨_, a.smul c, by simp +contextual [e]⟩

@[fun_prop] protected theorem add (h : Trop f) (k : Trop g) : Trop fun z => f z + g z := fun R =>
  let ⟨_, a, d⟩ := h R; let ⟨_, b, e⟩ := k R; ⟨_, a.add b, by simp +contextual [d, e]⟩

@[fun_prop] protected theorem sup (h : Trop f) (k : Trop g) : Trop fun z => f z ⊔ g z := fun R =>
  let ⟨_, a, d⟩ := h R; let ⟨_, b, e⟩ := k R; ⟨_, a.sup b, by simp +contextual [d, e]⟩

@[fun_prop] protected theorem neg (h : Trop f) : Trop fun z => -f z := by simpa using h.smul (-1)

@[fun_prop] protected theorem sub (h : Trop f) (k : Trop g) : Trop fun z => f z - g z := h.add k.neg

@[fun_prop] protected theorem inf (h : Trop f) (k : Trop g) : Trop fun z => f z ⊓ g z := by simpa [max_neg_neg] using (h.neg.sup k.neg).neg

theorem comp (h : Trop f) (γ : ι → GL (Fin 3) ℚ_[ℓ]) (e : ι → ι') : Trop fun z => f (γ • (z ∘ e)) := fun R => by
  obtain ⟨S, s⟩ := IsFn.exists_mapsTo (𝕜 := ⊥) (φ := fun (z : ι' → Hs) i => γ i • z (e i)) (by fun_prop) R
  obtain ⟨F, a, b⟩ := h S
  obtain ⟨F', c, d⟩ := a.exists_moved γ e
  exact ⟨F', c, fun z m => (b _ (s m)).trans (d z)⟩

end Trop

theorem Corner.exists_region (v : Corner ι) : ∃ R, v.star ⊆ region (ι → Hs) R := by
  obtain ⟨R, r⟩ := Half.exists_region fun i => (v i).pt
  refine ⟨R + 1, fun z m => mem_region_pi.2 fun i => mem_region_iff_height.2 ?_⟩
  grw [height_le_spread (v i).pt, hat_pos_iff.1 (m i), mem_region_iff_height.1 (mem_region_pi.1 r i), pow_succ']

def Corner.nulls (v : Corner ι) : Submodule ℝ ((ι → Hs) → ℝ) :=
  .span ℝ {F | ∃ a ∈ affines ι, ∃ f, IsPiecewiseLinear f ∧ ∀ z ∈ v.star, F z = a (pos ∘ z) * f (pos ∘ z)}

end SteinbergRankThree.Picard.Minors
