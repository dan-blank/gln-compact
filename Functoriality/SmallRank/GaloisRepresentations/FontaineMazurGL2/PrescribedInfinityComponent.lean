import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.IdeleCharacterExtension
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.RegularWeightDefs
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistingCharacter
import Functoriality.SmallRank.GaloisRepresentations.RankOne.LiftingTheorems
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
section
open scoped NumberField Topology Classical ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.A IsDedekindDomain NumberField Filter WithZero QuaternionJacquetLanglands.HeckeCharacterExtension₃ BaseChangeAndInduction.QuadraticCharacterInduction TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev afH plE completionTransportEquiv localIdeleEmbedding₂ jIH principalIdele₂ RP CP uR iR iC)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.PrescribedInfinityComponent
abbrev ArchimedeanUnits (K : Type) [Field K] : Type := (RP K → ℝˣ) × (CP K → ℂˣ)
theorem exists_hecke_extension_prescribed_infinity {K : Type} [Field K] [NumberField K] {A : Type} [CommGroup A] (lam : ArchimedeanUnits K →* ℂˣ) (cl : Continuous lam)
    (j : A →* (FiniteAdeles₄ K)ˣ) (l : A →* ℂˣ) (B : Subgroup (FiniteAdeles₄ K)ˣ) (hB : IsOpen (B : Set (FiniteAdeles₄ K)ˣ))
    (h : ∀ a x, ∀ b ∈ B, io K a * j x * b = 1 → l x = lam (principalIdele₂ K a).1) :
    ∃ χ : Hecke K, (∀ x, χ.χ (x, 1) = lam x) ∧ ∀ x, χ.χ (1, j x) = l x := by
  let r : Kˣ →* ℂˣ := (lam.comp ((MonoidHom.fst _ _).comp (principalIdele₂ K)))⁻¹
  obtain ⟨μ, hμ⟩ := WeilDeligneTheory.B.extend_div div_C (((io K).coprod j).coprod B.subtype)
    ((r.coprod l).comp (MonoidHom.fst (Kˣ × A) B)) (by
      rintro ⟨⟨a, x⟩, b⟩ hz
      show (lam (principalIdele₂ K a).1)⁻¹ * l x = 1
      rw [h a x b b.2 hz, inv_mul_cancel])
  have h1 : ∀ a, μ (io K a) = r a := fun a => by simpa using hμ ((a, 1), 1)
  have h2 : ∀ x, μ (j x) = l x := fun x => by simpa using hμ ((1, x), 1)
  have h3 : ∀ b ∈ B, μ b = 1 := fun b hb => by simpa using hμ ((1, 1), ⟨b, hb⟩)
  have hc : Continuous μ := continuous_of_continuousAt_one _ (by
    rw [ContinuousAt, map_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hB.mem_nhds (one_mem B)] with x hx
    exact (h3 x hx).symm)
  refine ⟨⟨lam.coprod μ, (cl.comp continuous_fst).mul (hc.comp continuous_snd), fun a => ?_⟩, fun x => by simp,
    fun x => by simp [h2]⟩
  show lam (principalIdele₂ K a).1 * μ (io K a) = 1
  rw [h1]; exact mul_inv_cancel _
variable {F L : Type} [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [IsCMField L] [Algebra F L]
end TotallyRealModularity.PrescribedInfinityComponent
end
end
section
open scoped NumberField Topology Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory NumberField Filter Polynomial TotallyRealModularity.IdeleCharacterExtension₃
open AutomorphicRepresentationsGL
open PolarisedDeformation (c1 pt)
open PolarisedDeformation.quotientKrullDim LocalCoefficients.Lift
open LocalCoefficients.BaseChangeRankOne (IsUnramifiedLocalChar heckeCharCompNorm)
set_option linter.unusedSectionVars false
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
