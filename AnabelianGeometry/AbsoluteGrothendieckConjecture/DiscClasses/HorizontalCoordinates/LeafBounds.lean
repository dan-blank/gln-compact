import AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.HorizontalCoordinates.LocalizedRing

namespace AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries
noncomputable section
section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ}
  {L : LeafModule₂ p CC m h R f} {r : Fin (m + 1) → ℝ} {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC}

theorem smul_eq_C_smul_fractionVector (c : CC) (ψ : Fin R → LeafSeriesFractionField m CC) : c • ψ = (ik (C c) : LeafSeriesFractionField m CC) • ψ := by
  funext j
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply CC (PS m CC) (LeafSeriesFractionField m CC)]
  rfl

theorem exists_end_eq_nabla_and_aeval_eq (L : LeafModule₂ p CC m h R f) : ∃ A : Module.End CC (Fin R → LeafSeriesFractionField m CC), (∀ ψ, A ψ = L.na ψ) ∧
    (∀ P ψ, Polynomial.aeval A P ψ = L.pol P ψ) := by
  let A : Module.End CC (Fin R → LeafSeriesFractionField m CC) :=
    { toFun := L.na
      map_add' := nabla_row_add L
      map_smul' := fun c ψ => by simp only [smul_eq_C_smul_fractionVector, nabla_const_smul, RingHom.id_apply] }
  refine ⟨A, fun _ => rfl, fun P ψ => ?_⟩
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, LinearMap.add_apply, hP, hQ, connectionPolynomial_add]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, connectionPolynomial_monomial, ← Algebra.smul_def, LinearMap.smul_apply, smul_eq_C_smul_fractionVector,
      Module.End.pow_apply]
    rfl

variable [IsUltrametricDist CC] [CharZero CC]

end

end
end AbsoluteGrothendieck.DiscClassDeformation.HasHorizontalCoordinates
