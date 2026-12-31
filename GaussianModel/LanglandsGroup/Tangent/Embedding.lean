import GaussianModel.LanglandsGroup.Tangent.Defs
import GaussianModel.Foundations.Moduli.ProperCover.Main

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Moduli

variable {L L' : Lin} [World L] [World L'] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}

variable (Θ Θ') in
theorem exists_keepsFlow [Integers.Large L] [Integers.Large L'] (e : PartialFieldEmb (constants L) L') (le : e.range ≤ constants L') :
    ∃ (L₁ : Lin) (_ : World L₁) (_ : Integers.Large L₁) (φ : Ext L' L₁) (τ : PartialFieldEmb Θ.field L₁), φ.KeepsSlopes ∧ KeepsFlow Θ (Θ'.map φ.weak) τ ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → τ X = φ (e X) := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := exists_specZ Θ'
  obtain ⟨L₁, _, φ, keeps, large⟩ := GaussianFoundations.Large.exists_large R.primes R.swaps
  obtain ⟨τ, ext, -, gen, flow⟩ := R.smooth.exists_integers Θ (R.ext.toFieldEmbedding.compPartialFieldEmb e) fun _ _ _ ⟨X, m, x⟩ => x ▸ R.const (le ⟨X, m, rfl⟩)
  have act {ι : Type} [Finite ι] {X : L.Sub ι} (m : Θ.field X) ξ := R.act_ext φ (Θ₁ := Θ'.map (φ.comp R.ext).weak) (fun _ => rfl) ξ
    (R.smooth.moduli_le (gen.ge (SubField.sup_right ⟨X, m, rfl⟩)))
  have const {ι : Type} [Finite ι] {X : L.Sub ι} (n : Neutral X) : φ.toFieldEmbedding.compPartialFieldEmb τ X = φ.comp R.ext (e X) := congrArg (φ ·) (ext n)
  refine ⟨L₁, _, large, φ.comp R.ext, φ.toFieldEmbedding.compPartialFieldEmb τ, (keeps.comp R.keeps).slopes, ⟨fun n => ?_, fun m => (act m 0).1, fun t _ m => ?_⟩, const⟩
  · rw [const n]
    exact (φ.comp R.ext).neutral_iff.2 (le ⟨_, n, rfl⟩)
  · exact (act m (Flow.line.pos t)).2.trans (congrArg (φ ·) (flow _ m).symm)

end LanglandsGroupTheory
