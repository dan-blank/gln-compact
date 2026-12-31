import AbelianVarieties.ThetaFunctions.ComplexPoints.Compact
import AbelianVarieties.ThetaFunctions.GeometricPoints.ExponentialMap

namespace ThetaGeometricPoints.ExponentialDifferentials

open Five Filter Topology CategoryTheory AlgebraicGeometry ValuativeLift ComplexPointConvergence MonObj

variable {F : Type} [Field F] {n : ℕ}

structure Et (A : AbVar F) (n : ℕ) where
  S : Type
  [ring : CommRing S]
  [alg : Algebra F S]
  [algP : Algebra (MvPolynomial (Fin n) F) S]
  [tower : IsScalarTower F (MvPolynomial (Fin n) F) S]
  [et : Algebra.IsStandardEtale (MvPolynomial (Fin n) F) S]
  θ : sO F S ⟶ A.X
  [etaleChartIsOpenImmersion : IsOpenImmersion (lf θ)]
  o : S →ₐ[F] F
  one : 1 = tr o ≫ θ
  U : A.X.left.Opens
  le : ⊤ ≤ lf θ ⁻¹ᵁ U
  sec : ∀ a, ∃ s, ev (lf θ) U s = a
  mem : ∀ x ∈ U, x ∈ Set.range (lf θ)

attribute [instance] Et.ring Et.alg Et.algP Et.tower Et.et Et.etaleChartIsOpenImmersion

end ThetaGeometricPoints.ExponentialDifferentials
