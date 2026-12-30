import AbelianVarieties.ThetaFunctions.ThetaModel.ProductProjections
import AbelianVarieties.ThetaFunctions.PrincipalTorus.Defs

open Five ThetaGeometricPoints TorusPolarisation.T AnalyticThetaSeries.K ThetaAlgebraization ConjugateThetaModels Matrix Module
noncomputable section
namespace ThetaUniformization.UniformizationLemmas

variable {K M L : Fld} [NumberField K] [NumberField M] [NumberField L] {A : AbVar K} {e : Qb →+* ℂ}
  {ε : ℚ → Qb} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RationalVectorPair (Fin g) →+ ThetaGeometricPoints.Geo A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalVectorPair n →ₗ[ℚ] RationalVectorPair (Fin g)}
omit [NumberField K] [NumberField M]

theorem QuotientThetaModel.lf (h : QuotientThetaModel A X π) (l0 : l ≠ 0) (k : ∀ a ∈ ThetaAlgebraization.IntegralVectors₂ _, π (l • a) = 0) {γ : Gal K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : ThetaGeometricPoints.Geo A, (8 * l) • P = 0 → γ • P = P) :
    IsIdentityModEight ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ThetaUniformization.UniformizationLemmas

end
