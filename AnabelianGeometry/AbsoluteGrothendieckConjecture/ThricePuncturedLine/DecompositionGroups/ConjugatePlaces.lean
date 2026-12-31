import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
noncomputable section

theorem exists_Gk_eq_ringEquiv (φ : Kb ℚ ≃+* Kb ℚ) : ∃ σ : AbsGaloisGroup₂ ℚ, ∀ z : Kb ℚ, σ z = φ z :=
  ⟨AlgEquiv.ofRingEquiv (f := φ) (fun c => by simp only [eq_ratCast, map_ratCast]), fun _ => rfl⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
