import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistingCharacter
import Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Filter Polynomial TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL
open PolarisedDeformation (c1 pt)
open PolarisedDeformation.quotientKrullDim LocalCoefficients.Lift
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PrescribedInfinityComponent
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {F L : Fld} [NumberField F] [NumberField L]
theorem inf_abs (η : Hecke L) (z : ℂ) (φ : L →+* ℂ) :
    (η.mul (Hecke.abs L z)).cusp.inf φ = (η.cusp.inf φ).map (· + z) := by
  obtain ⟨k, u, e, h⟩ := η.exists_embeddingParam_cusp LocalCoefficients.locInf φ
  rw [inf_eq_pz_parE, inf_eq_pz_parE, e, Hecke.embeddingParam_cusp_eq LocalCoefficients.locInf _ φ k (u + z) fun y => ?_]
  · simp [pz]; ring
  have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simp
  show (η.χ (iE φ y) : ℂ) * ((abI (iE φ y) : ℝ) : ℂ) ^ z = _
  rw [h, Ch.abI_iE_eq_norm_sq, chC, chC, mul_add, Complex.cpow_add _ _ n0, mul_assoc, sq, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), two_mul z, Complex.cpow_add _ _ n0]
theorem potCrystalline_rank_one_of_weilDeligne {P hP} {R : Rep 1 (Ol l)} {φ} (h : WDl ι (ptk L P hP) R φ) : PadicHodge.D.IsPotentiallyCrystalline₂ L P R := by
  obtain ⟨V, ⟨lc, v⟩, -⟩ := h
  obtain ⟨j, hj⟩ := (PadicHodge.trans l).ex P hP lc.2.2.1
  have N0 : V.N = 0 := by
    obtain ⟨n, hn⟩ := V.nil
    have := congrArg Matrix.det hn
    rw [Matrix.det_pow, Matrix.det_zero, Matrix.det_unique] at this
    ext a b
    rw [Subsingleton.elim a default, Subsingleton.elim b default]
    exact pow_eq_zero_iff (by rintro rfl; simp at this) |>.1 this
  obtain ⟨H, -, c⟩ := ((PadicHodge.weilDeligneProperties_holds l).cris _ _ _ _ _ (v j hj)).1.2 N0
  exact PadicHodge.exists_finite_cris_of_crys_pullL (PadicHodge.local_admissibility_laws l) hj c
theorem glob [IsCMField L] (h : F ≤ L) {η : Hecke L} {ω : Hecke F} (H : ∀ᶠ v in cofinite, η.loc v (SymplecticTransfer.unif v) *
    η.loc (AutomorphicTensorProduct.cv v) (SymplecticTransfer.unif (AutomorphicTensorProduct.cv v)) * ω.loc (AutomorphicTensorProduct.und h v) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h v)) ^ AutomorphicTensorProduct.fd h v = 1) (x) :
    η.χ x * η.χ (cjI (cc L) x) * (heckeCharCompNorm h ω).χ x = 1 := by
  let κ := (η.mul (PotentialAutomorphyCyclicTowers.hcj η (cc L))).mul (heckeCharCompNorm h ω)
  have a : ∀ᶠ v in cofinite, ∀ b, κ.loc v b = 1 := by
    filter_upwards [H, LocalCoefficients.BaseChangeRankOne.unr_ae κ, (plE (cc L)).injective.tendsto_cofinite.eventually (LocalCoefficients.BaseChangeRankOne.unr_ae η),
      eventually_cofinite_und h (LocalCoefficients.BaseChangeRankOne.unr_ae ω)] with v e u0 u1 u2
    rw [← cv_eq_plE] at u1
    have n : (heckeCharCompNorm h ω).loc v (SymplecticTransfer.unif v) = ω.loc (AutomorphicTensorProduct.und h v) (SymplecticTransfer.unif (AutomorphicTensorProduct.und h v)) ^ AutomorphicTensorProduct.fd h v := by
      rw [← BaseChangeAndInduction.inertiaDegree_eq_residueDegree]
      exact (DFunLike.congr_fun (BaseChangeAndInduction.localCharacter_nmH_eq_characterCompNorm (h := h) (w := v) rfl ω) _).trans
        (LocalCoefficients.BaseChangeRankOne.ur_norm_of_ur (BaseChangeAndInduction.pointUnder_le h v) (c := ω.loc _) u2).2
    have : κ.loc v (SymplecticTransfer.unif v) = 1 := by
      rw [mul_loc, mul_loc, n, Hecke.loc_apply (PotentialAutomorphyCyclicTowers.hcj _ _), PotentialAutomorphyCyclicTowers.heckeConj_apply, hecke_cjI_unif_eq_loc η _ ((AutomorphicTensorProduct.conjPlace_conjPlace₂ v).symm.trans (cv_eq_plE _)) u1]
      exact e
    exact DFunLike.congr_fun (IsUnramifiedLocalChar.ext u0 (c' := 1) (fun _ _ => rfl) this)
  exact heckeChar_trivial_of_loc_trivial κ (Set.Finite.toFinset a) (fun v hv => by simpa using hv) x
end TotallyRealModularity.PrescribedInfinityComponent
end
end
