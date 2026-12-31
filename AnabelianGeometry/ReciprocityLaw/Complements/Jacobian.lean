import AnabelianGeometry.ReciprocityLaw.Complements.AbelJacobi
import AnabelianGeometry.ReciprocityLaw.Complements.AlbaneseDescent
import AnabelianGeometry.ReciprocityLaw.Complements.EffectiveDescent
import AnabelianGeometry.ReciprocityLaw.Complements.Rigidity
import AnabelianGeometry.ReciprocityLaw.Complements.TateModule


namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements

variable (jacobian : Jacobians.JacobianExists)
  (curves : ∀ (k : Type) [Field k] [CharZero k], CurvesOver k)
include jacobian curves

theorem jacobianOfCurve_of : JacobianOfCurve :=
  jacobianOfCurve_of_abelJacobi
    (abelJacobi_of jacobian rigidity (albaneseDescent_of effectiveDescent) curves)

theorem homologyIsTate_of (kummer : Reduction.Kummer) (weil : WeilPairingExists) : HomologyIsTate :=
  homologyIsTate_of_abelJacobi
    (abelJacobi_of jacobian rigidity (albaneseDescent_of effectiveDescent) curves) kummer weil

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements
