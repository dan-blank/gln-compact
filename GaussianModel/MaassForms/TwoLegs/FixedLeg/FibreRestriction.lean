import GaussianModel.MaassForms.TwoLegs.FixedLeg.GenericTranslates
import GaussianModel.MaassForms.TwoLegs.FixedLeg.TwoLegFunctions
import GaussianModel.Foundations.Nullstellensatz.Shadow.Defs
import GaussianModel.Foundations.Motives.Ramps.Means

noncomputable section
namespace Maass.Legs.Frozen
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Sheaf Filter Topology Rules
open GaussianFoundations.Fibres (corank sec)

variable {L Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {Z : Flow} {ι : Type} [Finite ι] {T : Set Site} {r e ε : ℝ}

def Fills (T : Set Site) (r e : ℝ) (S : Ω.Sub ι) : Prop := ∀ Y, On T Y → r * corank Y - e ≤ exc S Y

open Nullstellensatz GaussianFoundations.Flag Motives.RampLaws in
theorem exists_best [Complete Ω] (S : Ω.Sub ι) (T : Set Site) (r : ℝ) : ∃ E, On T E ∧ ∀ {Ω' : Lin} [Tensor Ω'] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') Y,
    On T Y → rk (j S ⊓ Y) - r * rk Y ≤ rk (S ⊓ E) - r * rk E := by
  refine ⟨_, shadow_on (Shadow.lawSupportedIn_ind S) T r, fun j Y o => ?_⟩
  have s := isShadow_shadow (Shadow.lawSupportedIn_ind (j S)) T
  have step : shadow T (ind (j S)) r = j (shadow T (ind S) r) := by simpa using congr($(shadow_img (Shadow.lawSupportedIn_ind S) j T) r)
  have a := s.le o; have b := s.eq r
  have d := meanOn_sub_le (y := shadow T (ind (j S))) (z := 0) (c := r) (bot_le (a := Y))
  rw [meanOn_apply_eq_mul_rk_add_excess (y := shadow _ _), step] at b
  simp only [meanOn_ind, meanOn_bot, meanOn_zero, rk_bot, ← Hom.map_inf, Emb.rk_eq] at a b d
  linarith

theorem fills_iff [Complete Ω] [Complete Ω'] (j : SitedFieldEmbedding Ω Ω') {S : Ω.Sub ι} : Fills T r e (j S) ↔ Fills T r e S := by
  refine ⟨fun h Y o => by simpa [corank] using h _ (j.on o), fun h Y o => ?_⟩
  obtain ⟨E, on, best⟩ := exists_best S T r
  specialize h E on
  rw [corank, excess_eq_rank_sub_rank_inf₂] at h ⊢
  rw [Emb.rk_eq]; linarith [best j Y o]

theorem exists_cancelled [Complete Ω] [Complete Ω'] {F : SubField Ω} {D : Ω.Sub Unit} (m : F D) (T : Set Site) (r : ℝ) : ∃ E, F E ∧
    ∀ (σ : PartialFieldEmb F Ω') X Q, On T X → On Tᶜ Q → rk Q = r → dist (σ E) X * (1 - r) ≤ 2 * dist (σ D) (X ⊔ Q) := by
  obtain ⟨D, rfl⟩ := F.exists_incl m
  obtain ⟨E, on, best⟩ := exists_best D T ((1 + r) / 2)
  refine ⟨_, F.incl_mem E, ?_⟩
  rintro σ X Q x q rfl
  specialize best σ.toSitedFieldEmbedding X x
  rw [← σ.toSitedFieldEmbedding.rk_eq (D ⊓ E), ← σ.toSitedFieldEmbedding.rk_eq E, Hom.map_inf] at best
  replace on := σ.toSitedFieldEmbedding.on on
  simp only [← σ.toFEmb_apply]
  generalize σ.toSitedFieldEmbedding D = D, σ.toSitedFieldEmbedding E = E at *
  have a : exc E (X ⊔ Q) = exc E X * (1 - rk Q) := by
    simpa [exc, ← sup_sup_distrib_right, sup_assoc] using excess_sup_pow₂ (On.indep_compl on q) (On.indep_compl x q)
  have b := excess_triangle₄ E D (X ⊔ Q); have d := excess_mono₃ (le_sup_left (a := X) (b := Q)) (le_refl D)
  rw [excess_eq_rank_sub_rank_inf₂ E D, inf_comm] at b; rw [excess_eq_rank_sub_rank_inf₂ X D, inf_comm] at d
  rw [dist_eq_two_mul_excess E, dist_eq_excess_add_excess]; linarith

theorem Fills.map [Complete Ω] [Complete Ω'] {F : SubField Ω} {S : Ω.Sub ι} (h : Fills T r e S) (σ : PartialFieldEmb F Ω') (m : F S) : Fills T r e (σ S) := by
  obtain ⟨S, rfl⟩ := F.exists_incl m
  exact (fills_iff σ.toSitedFieldEmbedding).2 ((fills_iff _).1 h)

variable [World L] [Sheaves L] [Places L] {c : Curve L Z} {y : c.Point} {S X X' : L.Sub ι}

variable (fine : y.Fine) (g : Mat ι Unit)
include fine

end Maass.Legs.Frozen
