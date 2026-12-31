import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Atlas
import GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section
namespace FormsAsCovers.Summit
open GaussianFoundations.Laurent Grand Grand.Limit FormsAsCovers.Graph Filter
open Grand.Variety (late ev od emb)
open scoped Pointwise

namespace Source
variable {d : ℕ} {W : Source d}

theorem eventually_thin_mono [NeZero d] {ψ a} (m : W.monos.Mono ψ a) {δ : ℝ} (pos : 0 < δ) : ∀ᶠ i in late, W.Thin δ {(-ψ, a i)} := by
  obtain ⟨c, units, -, -, σ⟩ := W.𝓚.exists_sizes W.𝓢 W.dim (NeZero.pos d) (ℚ ∙ ψ).subtype.toAddMonoidHom (W.scalars.scalar · ·.1) (adjoins _)
  obtain ⟨σ, tiny⟩ := σ _ (fun δ p => ⟨δ, p, fun _ => id⟩) fun δ p => ⟨δ, p, fun _ => id⟩
  refine (σ.cauchy (Set.finite_singleton (-⟨ψ, Submodule.mem_span_singleton_self ψ⟩, a)) ?_ pos).mono fun i h => ⟨Set.finite_singleton _, ?_⟩
  · rintro _ rfl; change W.monos.Mono (- -ψ) a; rwa [neg_neg]
  simpa only [Set.image_singleton, tiny, units, units_subtype, Submodule.coe_neg] using h

theorem Piece.Narrows.tendsto {A : W.Piece} {t : ℕ → Set W.Term} (h : A.Narrows (.range t)) (mem : ∀ i, ∀ p ∈ t i, p.1 ∈ A.V)
    (thin : ∀ δ > 0, ∀ᶠ i in late, W.Thin δ (t i)) : Tendsto (Powers.term W.x '' t ·) late (A.chart.variety.sections 0) := fun _ u =>
  let ⟨δ, p, k⟩ := h.sections u; (thin δ p).mono fun i => k _ ⟨i, rfl⟩ (mem i)

end Source

namespace Counted
variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P}

theorem eventually_quot {ψ a} (m : W.monos.Mono ψ a) :
    ∀ᶠ A in W.models, ∀ n, ψ ∈ (A.piece n).V → Tendsto (fun i => {W.x (-ψ) * emb (Op W.Ω) W.F (a i)}) late ((A.piece n).chart.variety.sections 0) :=
  (W.eventually_narrows (Set.countable_range fun i => {(-ψ, a i)})).mono fun _ k n i =>
    ((k n).tendsto (by rintro _ _ rfl; exact neg_mem i) fun _ => Source.eventually_thin_mono m).congr fun _ => Set.image_singleton (f := Powers.term W.x)

namespace Atlas
variable {A : W.Atlas} (Y : A.model.Over)

def lim : (ℕ → W.F) →+* Y.Ring := (Pi.constRingHom ..).comp ((UltraPower.map late Y.change.hom).toRingHom.comp (UltraPower.mk late))

def matrix (a : ℕ → Op W.Ω) : Y.Ring := lim Y (emb _ _ ∘ a)

end Atlas

end Counted
end FormsAsCovers.Summit
