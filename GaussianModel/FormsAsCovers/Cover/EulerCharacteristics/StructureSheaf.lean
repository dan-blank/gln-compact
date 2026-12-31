import GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.GradedComplexes Grand.Limit RamanujanBound RamanujanBound.Axes CategoryTheory Limits FormsAsCovers.Tests FormsAsCovers.Tests.Cox FormsAsCovers.Graph Filter
open scoped ENNReal

variable {K P : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {d : ℕ}

variable [Meets d P]

structure IsStructure (T : Sheaves P) (χ : T.Ob → ℝ) (O : T.Ob) : Prop where
  convex {u} : u ∈ T.Nef → IsConvex u
  test (Q) : T.IsTest Q 1 χ
  euler {u} : u ∈ T.Div → χ (T.twist u O) = volume u
  mass_le {U D} : U ∈ T.Nef → U - D ∈ T.Nef → 0 ≤ D →
    T.mass (T.cone D (T.twist U O)) ≤ (d + 2) * ∑ n ∈ .range (d + 2), χ (T.twist (n • T.H) (T.cone D (T.twist U O)))

end FormsAsCovers.Cover.Thick
