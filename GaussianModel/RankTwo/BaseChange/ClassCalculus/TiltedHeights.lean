import GaussianModel.MaassForms.Variety.Classes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.Variety.Degree.Family
import GaussianModel.Foundations.Slopes.Packing

noncomputable section
namespace RankTwoForms.Change
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι] {A : L.Sub ι} {c : ℝ}

theorem ht_le_iff : Bdl A ∧ GaussianFoundations.ht A ≤ c ↔ ∀ Λ : ℕ, tiltHt Λ A ≤ c := by
  refine ⟨fun h Λ => (tiltHt_le_ht Λ.cast_nonneg h.1).trans h.2, fun h => (Degrees.closed c).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)⟩
  obtain ⟨Λ, l⟩ := exists_nat_gt (c / ε)
  obtain ⟨B, b, -, q⟩ := exists_tiltHt' Λ.cast_nonneg A
  rw [div_lt_iff₀ e] at l
  rw [dist_comm] at q
  exact ⟨B, ⟨b, by linarith [h Λ, show 0 ≤ Λ * dist A B by positivity]⟩, lt_of_mul_lt_mul_left (by linarith [h Λ, ht_nonneg b]) Λ.cast_nonneg⟩

variable {Ω : Lin} [Tensor Ω] (V : Variety Ω (Fin 2)) {N A : Ω.Sub Unit}

theorem emb_pack {Ω' : Lin} [Tensor Ω'] {F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} {Y} (e : PartialFieldEmb F Ω') (c : F Φ) (y : F Y) : e (pack Φ Y) = pack (e Φ) (e Y) := by
  simp (disch := in_class) [pack]

theorem isPacking_emb {Ω' : Lin} [Tensor Ω'] {F : SubField Ω} {Φ : Ω.Sub (ι ⊕ Unit)} (e : PartialFieldEmb F Ω') (c : F Φ) (p : IsPacking Φ) : IsPacking (e Φ) := by
  refine ⟨⟨e (packBase Φ), ?_⟩, ?_, ?_, ?_⟩
  · simpa [c, F.packBase c] using congrArg (e ·) p.packs.map_fst
  · simpa [c] using congrArg (e ·) p.target
  · simpa (disch := in_class) using congrArg (e ·) p.functional
  · simpa (disch := in_class) using congrArg (e ·) p.injective

end RankTwoForms.Change
