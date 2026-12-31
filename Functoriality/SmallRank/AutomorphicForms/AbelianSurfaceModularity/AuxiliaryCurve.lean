import Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.SolubleFieldChebotarev
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DeterminantOnDisc
import Functoriality.SmallRank.EllipticCurves.GaloisImage.TeichmullerSection
import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField WeierstrassCurve MoretBaillyTheory MoretBaillyTheory.WeierstrassNormalFormTorsion MoretBaillyTheory.TorsionBasisGaloisMatrices
open EllipticTateModule TotallyRealModularity.PotentialModularityFields₂ TotallyRealModularity.SolubleFieldChebotarev
open EllipticTateModule.TeichmullerQuadraticTwisting (nat_smul_mem)
noncomputable section
namespace TotallyRealModularity.AbelianSurfaceAuxiliary
namespace AuxiliaryCurveSolubleStep
theorem kf {l : ℕ} {F : Fld} {r : Rep 2 (ZMod l)} (z : IsOpenKernelHom (Gal F) r) (fF : FiniteDimensional ℚ F) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g, g ∈ Gal N ↔ g ∈ Gal F ∧ r g = 1 := by
  obtain ⟨h, N, fN, k⟩ := z
  obtain ⟨L, fL, e⟩ := fld_of_sub ⟨⟨⟨{g | g ∈ Gal F ∧ r g = 1}, fun a b => ⟨mul_mem a.1 b.1, by
      rw [h _ a.1 _ b.1, a.2, b.2, mul_one]⟩⟩, one_mem _, hom_one h⟩, fun {x} a => ⟨inv_mem a.1, by
      simpa [a.2, hom_one h] using (h _ a.1 _ (inv_mem a.1)).symm⟩⟩ (AutomorphyLiftingStatement.fd_sup fF fN)
    fun g hg => ⟨(mem_Gal_sup.1 hg).1, k g (mem_Gal_sup.1 hg)⟩
  exact ⟨L, fL, fun g => by rw [e]; rfl⟩
variable {l : ℕ} [Fact l.Prime] {F : Fld} {E : WeierstrassCurve Qb} {β : (Fin 2 → ZMod l) →+ Pt E} {r : Rep 2 (ZMod l)}
theorem rep (hE : IsEllipticCurveOver F E) (hβ : IsTorsionBasis₂ E l β) : ∃ R : Rep 2 (ZMod l), IsOpenKernelHom (Gal F) R ∧
    (∀ g ∈ Gal F, (R g).val.det = um l (ez l g)) ∧ (∀ g ∈ Gal F, Eqv E β 1 g (R g).val) ∧ ∀ g ∈ Gal (tf F E l), R g = 1 := by
  obtain ⟨hadd, -, -, htf, htl⟩ := L.existenceProperty F E hE
  obtain ⟨⟨e, ρ, hT⟩, hT2⟩ := htl l
  obtain ⟨R, h, d, q⟩ := basis_rep MoretBaillyTheory.torsionBasisReduction_holds hE hadd hT (hT2 e ρ hT).1 hβ
  obtain ⟨f, -, t⟩ := htf l (Fact.out : l.Prime).ne_zero
  have k : ∀ g ∈ Gal (tf F E l), R g = 1 := fun g hg => Units.ext (eqv_unique hβ.1 (q g ((t g).1 hg).1) fun m => by
    simpa [act] using (((t g).1 hg).2 (β m) (by rw [← map_nsmul]; simp [← Nat.cast_smul_eq_nsmul (ZMod l)])).symm)
  exact ⟨R, ⟨h, _, f, fun g hg => k g hg.2⟩, fun g hg => by rw [d, det_reduction_eq_toZMod_det, L.tateDeterminantCyclotomic_holds l F E e ρ hE hT g hg]; rfl, q, k⟩
theorem bas (l : ℕ) [Fact l.Prime] (hE : IsEllipticCurveOver F E) : ∃ β, IsTorsionBasis₂ E l β := by
  obtain ⟨⟨e, ρ, hT⟩, -⟩ := (L.existenceProperty F E hE).2.2.2.2 l
  exact (tate_basis hT (L.existenceProperty F E hE).1).imp fun _ h => h.1
end AuxiliaryCurveSolubleStep
open AuxiliaryCurveSolubleStep
end TotallyRealModularity.AbelianSurfaceAuxiliary
end
end
