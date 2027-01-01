import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.ComplementarySections
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.TranslationDirectImage
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.FrameChange
import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CoverSquare

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology Set OpHom
open Grand.Limit (IsConvex)
open Grand.Variety (emb late)
open scoped Pointwise Grand.Volume

variable {P P' ι : Type} [Limit.Divisors P'] {d : ℕ} [FormsAsCovers.Graph.Meets d P] {W : Counted P} {A : W.Atlas}

theorem eventually_systems {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} [Fintype ι] (H : W.Fibres 𝓖 ι) (i : ι) (E : Submodule ℚ (Exponent n))
    [Countable E] (𝓡 : Set (Set (Op (Sht (matrices L) n)))) [Countable 𝓡] : ∀ᶠ A in W.models, ∀ Y : A.Places P', ∀ ε > 0, ∃ δ > 0, ∀ s : Finset E, ∀ᶠ j in late, ∀ R ∈ 𝓡,
      Variety.Cover.Tiny 𝓖.factor.H δ R → Y.model.IsSystem ε 0 (thin 𝓖 (H.f i) (W.x <| (port H i).exp ·.1) j (s : Set E) R) := by
  obtain ⟨𝒦, sure, known⟩ := W.exists_known (P' := P')
  have each (φ) : W.monos.Mono ((port H i).exp φ) (ofFEmb (H.emb i) <| unit 𝓖 φ ·) := by
    unfold unit; split_ifs with h; exacts [by simpa [h] using! W.monos.one, (port H i).mono φ]
  filter_upwards [known, Counted.eventually_models_pairwise_piece fun _ => eventually_countable_forall.2 fun R : 𝓡 => sure (ofFEmb (H.emb i) '' R.1),
    eventually_countable_forall.2 fun ψ : E => (W.eventually_mem ((port H i).exp (-ψ.1))).and (Counted.eventually_quot (each (-ψ.1)))] with A known rows quot Y ε pos
  obtain ⟨δ, z, known⟩ := known Y _ (Model.eventually_isSystem _ (half_pos pos))
  refine ⟨_, half_pos z, fun s => ((Model.tendsto_systems (X := Y.model)).1 (tendsto_range (X := Y.model) (z := fun j (ψ : s) => W.x ((port H i).exp ψ.1.1) * H.f i (unit 𝓖 (-ψ.1.1) j))
    fun ψ => ?_) _ (half_pos pos)).mono fun j h R m tiny => ?_⟩
  · obtain ⟨k, m⟩ := (quot ψ).1.exists
    exact (((quot ψ).2 k m).mono_right (Model.sections_le_systems (X := Y.model) (n := k) (Q := 0) .zero)).congr fun _ => by rw [← map_neg, neg_neg]; rfl
  rw [thin, image_eq_range _ (s : Set E), ← show emb _ W.F '' (ofFEmb (H.emb i) '' R) = H.f i '' R from image_image ..]
  exact (Model.IsSystem.tens (known _ 1 (rows 0 1 one_pos ⟨R, m⟩) ((port H i).tiny z.le tiny)) h).mono (add_halves ε).le (add_zero 0).le

end FormsAsCovers.Summit.Far.Halves.Kept
