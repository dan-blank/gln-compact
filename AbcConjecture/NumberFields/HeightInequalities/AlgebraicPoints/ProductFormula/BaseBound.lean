import AbcConjecture.NumberFields.AllDegrees.Vojta.ExplicitBounds.Descent

noncomputable section
namespace AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
open AbcNumberFields.V AbcNumberFields.DegreeFree NumberField

namespace BaseOf

theorem calcOne_mono {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {n s k Q Q₁ : ℕ}
    {J : ℝ} (h : CalcOne F ι κ n s k Q J) (hQ : Q ≤ Q₁) : CalcOne F ι κ n s k Q₁ J := by
  intro z ρ u g τ γ M h1 h2 h3 h4 h5
  refine h z ρ u g τ γ M h1 (fun i => ⟨⟨(h2 i).1.1, fun a => ?_⟩, (h2 i).2⟩) h3 h4 h5
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (UniformInequality.logHouse_nonneg₆ _)).trans ((h2 i).1.2 a)

end BaseOf

end AbcNumberFields.DegreeFree.Vojta.VojtaExplicitBounds
