import GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.DegreeFormula

namespace FormsAsCovers.Near.Number

open Filter Tests Tests.Space Tests.Sheaves FormsAsCovers.Near.Cross
open MvPolynomial (X)

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {π : Patch Y k Λ} {w : Weight Λ} {U W B B' E Z u Ω : P → ℝ} {G : Fin k × Fin k → P → ℝ}

noncomputable def degree {T : Sheaves P} (F : T.Formal Ω) (π : Patch Y k Λ) (w : Weight Λ) (G : Fin k × Fin k → P → ℝ) (t : T.Ob → ℝ) : ℝ :=
  ∑ x, F.res (G x) (T.op (π.form w x.1 x.2) t)

end FormsAsCovers.Near.Number
