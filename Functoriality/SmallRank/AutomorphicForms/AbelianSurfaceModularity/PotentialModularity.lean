import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Main
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom ez um IsEllipticCurveOver GoodAt TorIso Cen E₁ SplC IsComplexConjugation₄ tf Tate du md)
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem off_smul)
open TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev TotallyRealModularity.Pg
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary

theorem dual_one {l : ℕ} [Fact l.Prime] {H : Subgroup G} {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h : DualRed H R r) {g : G}
    (hg : g ∈ H) (h1 : R g = 1) : r g = 1 := by
  obtain ⟨i, X, e⟩ := h
  have e1 := e g hg
  have h2 : (red R g).val = 1 := by simp [red, h1]
  rw [h2] at e1
  have e2 : (((r g)⁻¹.val)ᵀ).map i = 1 := by
    have : X⁻¹.val * (X.val * (((r g)⁻¹.val)ᵀ).map i * X⁻¹.val) * X.val = X⁻¹.val * 1 * X.val := by rw [← e1]
    simpa [mul_assoc] using this
  have e3 : ((r g)⁻¹.val)ᵀ = 1 := by
    ext a b
    apply i.injective
    have := congrFun (congrFun e2 a) b
    simpa [Matrix.one_apply, apply_ite i] using this
  have e4 : (r g)⁻¹ = 1 := Units.ext (by simpa using e3)
  simpa using e4

end TotallyRealModularity.AbelianSurfaceAuxiliary
