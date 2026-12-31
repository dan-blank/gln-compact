import AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace Five.AlgebraicClosureGalois

variable {p : ℕ} [Fact p.Prime]

instance isAlgClosure_algebraicNumbers₂ : IsAlgClosure ℚ Qb := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance isGalois_algebraicNumbers : IsGalois ℚ Qb := IsAlgClosure.isGalois ℚ Qb

end Five.AlgebraicClosureGalois
