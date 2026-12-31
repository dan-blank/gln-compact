import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.GrothendieckQuasiUnipotence
import Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open BaseChangeAndInduction (ch lch nu)
open WeilDeligneTheory (ptV)

noncomputable section
namespace DworkFamily.FiniteOrderTwist
open PolarisedDeformation
set_option linter.unusedSectionVars false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem localComponentClass_heckeChar (κ : Hecke K) (v : AutomorphicTensorProduct.Pl K) : AutomorphicTensorProduct.localComponentClass κ.cusp v = ch (lch κ v) := by
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep (κ.cusp.loc v) (LocalCoefficients.chr (ptV K v) (lch κ v)) :=
    AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalCoefficients.locF_holds _ _ _ v).2.2.1 _ (κ.isLoc v))
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso i

theorem ord_eq_one_of_norm_eq_inv₂ {v : AutomorphicTensorProduct.Pl K} (x : (ptV K v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    WeilDeligneTheory.E.F.od x = 1 := by
  have n1 : ‖x.val‖ = SymplecticTransfer.qv (ptV K v).v ^ (-WeilDeligneTheory.E.F.od x) := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ x)
  have n2 : SymplecticTransfer.qv v ^ (-WeilDeligneTheory.E.F.od x) = SymplecticTransfer.qv v ^ (-1 : ℤ) := by
    rw [zpow_neg_one, ← hx]; exact n1.symm
  have := zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ v) (SymplecticTransfer.one_lt_residueCard₇ v).ne' n2
  omega

theorem nu_val {v : AutomorphicTensorProduct.Pl K} (z : ℂ) (x : (ptV K v).Kˣ) (hx : ‖x.val‖ = (SymplecticTransfer.qv v)⁻¹) :
    (nu (ptV K v) z x : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z) := by
  rw [PolarisedDeformation.kb.normPowerChar_apply_eq_cpow, ord_eq_one_of_norm_eq_inv₂ _ hx]
  show ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ _ = _
  simp

theorem sat_unif (gl : BaseChangeAndInduction.Glob) (v0 : AutomorphicTensorProduct.Pl K) (κ : Hecke K) : ∀ᶠ v in cofinite,
    AutomorphicTensorProduct.sat (κ.cusp.loc v) = {(κ.loc v (SymplecticTransfer.unif v) : ℂ)} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs⟩ := gl K 1 κ.cusp v0 one_pos
  filter_upwards [hs] with v hv
  obtain ⟨-, -, -, -, -, -, -, -, -, hz, -, -, -⟩ := gl K 1 κ.cusp v one_pos
  obtain ⟨-, Z, h1, h2⟩ := hz hv
  rw [localComponentClass_heckeChar, (BaseChangeAndInduction.cuspidal_charClass (κ.loc_cont v)).supp] at h2
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 (by simpa using (congrArg Multiset.card h2).symm)
  have e : lch κ v = nu _ z := BaseChangeAndInduction.charClass_injective (by simpa using h2)
  have hx : ‖((SymplecticTransfer.unif v : (ptV K v).Kˣ)).val‖ = (SymplecticTransfer.qv v)⁻¹ := SymplecticTransfer.norm_unif v
  have e2 : (κ.loc v (SymplecticTransfer.unif v) : ℂ) = (nu (ptV K v) z (SymplecticTransfer.unif v) : ℂ) := by
    rw [← e]; rfl
  rw [h1, e2, nu_val z _ hx]
  simp

theorem c1_gen (χ : G → (Ol l)ˣ) (g : G) : (gen (c1 χ) g).val = Matrix.diagonal fun _ : Fin 1 => ((χ g : Ol l) : Ql l) := by
  ext i j
  rw [Subsingleton.elim i j]
  simp [gen, TensorProductLifting.diagonalCharacters_val₂]

theorem charpoly_char_eq_X_sub_C (χ : G → (Ol l)ˣ) (g : G) (ι : Ql l ≃+* ℂ) : (gen (c1 χ) g).val.charpoly.map ι.toRingHom =
    X - C (ι ((χ g : Ol l) : Ql l)) := by
  rw [c1_gen, Matrix.charpoly_diagonal]
  simp

theorem attached_twist_heckeChar (gl : BaseChangeAndInduction.Glob) (v0 : AutomorphicTensorProduct.Pl K) (hn : 0 < n) {π : Cusp K (Fin n)} {κ : Hecke K} {ι : Ql l ≃+* ℂ} {e : ℤ}
    {R : Rep n (Ol l)} {χ : G → (Ol l)ˣ} (h0 : IsAttachedIntegerExponent π ι e R) (a : IsAttachedIntegerExponent κ.cusp ι 0 (c1 χ)) :
    IsAttachedIntegerExponent (π.tw κ) ι e (TensorProductLifting.tw R χ) := by
  obtain ⟨r0, -, f⟩ := ka.isAttachedIntegerExponent_iff.1 h0
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 a
  have tw := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.ae_tw gl {AutomorphicTensorProduct.cf π hn} κ)
  have st := AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (sat_unif gl v0 κ)
  refine ka.isAttachedIntegerExponent_iff.2 ⟨AutomorphicRepresentationsGL.rep_tw r0 (TensorProductLifting.isRep_diagonalCharacters_iff.1 r1 0), ka.sph_AE _, ?_⟩
  obtain ⟨B, hB⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and f f1) (AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_and tw st)
  refine ⟨B, fun P m o => ?_⟩
  obtain ⟨⟨⟨un, fr⟩, un1, fr1⟩, ht, hs⟩ := hB P m o
  refine ⟨fun g hg => Units.ext ?_, fun φ hφ => ?_⟩
  · have h1 := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (un1 g hg)
    simp only [c1_gen, Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq] at h1
    rw [AutomorphicRepresentationsGL.gen_tw, un g hg, h1]
    simp
  · have c0 : ((χ φ⁻¹ : Ol l) : Ql l) ≠ 0 := (Units.map (algebraMap (Ol l) (Ql l) : Ol l →* Ql l) (χ φ⁻¹)).ne_zero
    set c := ((χ φ⁻¹ : Ol l) : Ql l) with hc
    have h1 := fr1 φ hφ
    rw [charpoly_char_eq_X_sub_C, ka.tF, dif_pos m, hs m] at h1
    have h2 : ι c = (κ.loc (pt K P m).v (SymplecticTransfer.unif (pt K P m).v) : ℂ) := by
      have := congrArg (Polynomial.eval (ι c)) (h1.trans (by simp [AutomorphicRepresentationsGL.polyOf]; rfl) :
        X - C (ι c) = X - C (κ.loc (pt K P m).v (SymplecticTransfer.unif (pt K P m).v) : ℂ))
      simpa [sub_eq_zero] using this
    have h3 := ka.charpoly_map_of_smul_conj (A := c • (gen R φ⁻¹).val) (1 : GL (Fin n) (Ql l)) (c := c⁻¹) (inv_ne_zero c0) ι
      (M := ka.tF π e P) (by simpa [smul_smul, inv_mul_cancel₀ c0] using fr φ hφ)
    rw [AutomorphicRepresentationsGL.gen_tw]
    refine h3.trans (congrArg _ ?_)
    have h4 := ht m
    simp only [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.twI, Multiset.map_singleton, Multiset.singleton_bind] at h4
    rw [ka.tF, ka.tF, dif_pos m, dif_pos m]
    have h5 : AutomorphicTensorProduct.sat ((π.tw κ).loc (pt K P m).v) = (AutomorphicTensorProduct.sat (π.loc (pt K P m).v)).map
        (· * (κ.loc (pt K P m).v (SymplecticTransfer.unif (pt K P m).v) : ℂ)) := h4
    rw [h5, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp_apply, map_inv₀, inv_inv, h2]
    ring

end DworkFamily.FiniteOrderTwist
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open BaseChangeAndInduction (ch lch nu)
open WeilDeligneTheory (ptV)

noncomputable section
namespace DworkFamily.FiniteOrderTwist
open PolarisedDeformation
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem rep_loc {k : Fld} {P : Ideal Zb} {χ : G → (Ol l)ˣ} (r : IsRep (Gal k) (c1 χ)) : IsRep (loc k P) (c1 χ) :=
  r.mono inf_le_right

theorem deRham_weight_zero_of_smooth (hL : PadicHodge.T.HodgeTateDeRhamProperties l) (hT : PadicHodge.T.Trans l) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P)
    {χ : G → (Ol l)ˣ} (r : IsRep (Gal K) (c1 χ)) (s : Sm (Gal K) χ) : PadicHodge.D.dR 1 l K P (c1 χ) fun _ => {0} := by
  have fd : FiniteDimensional ℚ K := inferInstance
  obtain ⟨N, fN, hN⟩ := s
  refine ⟨⟨fd, hP, hl, rep_loc r⟩, fun j hj => ?_⟩
  set M : Fld := K ⊔ N with hM
  have fM : FiniteDimensional ℚ M := inferInstance
  have gK : Gal M ≤ Gal K := Gal_anti le_sup_left
  have gN : Gal M ≤ Gal N := Gal_anti le_sup_right
  have rM : IsRep (Gal M) (c1 χ) := r.mono gK
  have hle : PadicHodge.localGaloisComap j M P ≤ PadicHodge.localGaloisComap j K P := fun g hg => ⟨hg.1, gK hg.2⟩
  have rH := (hT.rep 1 P j K _ hj fd).1 (rep_loc r)
  have rH' := (hT.rep 1 P j M _ hj fM).1 (rep_loc rM)
  have one : ∀ g ∈ PadicHodge.localGaloisComap j M P, PadicHodge.localPullbackRep j (c1 χ) g = 1 := fun g hg => by
    have : χ (PadicHodge.res j g) = 1 := hN _ (gK hg.2) (gN hg.2)
    refine Units.ext ?_
    show (gen (c1 χ) (PadicHodge.res j g)).val = 1
    rw [c1_gen, this]
    simp
  obtain ⟨c, t⟩ := hL.unr 1 _ _ rH' fun g hg _ => one g hg
  have dR' := hL.cris_dR _ _ _ c
  have ht' := hL.hodgeTateOfDeRham _ _ _ dR'
  have op := (hT.op P j M hj fM).1
  obtain ⟨d1, d2⟩ := hL.desc 1 _ _ _ hle rH
  have ht := d2 ht'
  refine ⟨d1 dR', ?_⟩
  have key := (hL.res 1 _ _ (PadicHodge.localPullbackRep j (c1 χ)) (PadicHodge.localPullbackRep j (c1 χ)) 1 1 op (fun g hg => by simpa using hle hg)
    (fun g _ => by simp)).2.2.2.1 ht
  simpa using (key.2 1 {0}).2 (by simpa using t 1)

theorem conjSelfDual_twist_heckeChar {π : Cusp K (Fin n)} {κ : Hecke K} (cπ : IsUnitaryConjSelfDual π) (cκ : IsUnitaryConjSelfDual κ.cusp) : IsUnitaryConjSelfDual (π.tw κ) := by
  obtain ⟨uπ, _, e1⟩ := cπ
  obtain ⟨uκ, _, e2⟩ := cκ
  refine ⟨BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary π κ (κ.unitary_iff.1 uκ) uπ, inferInstance, ?_⟩
  have hq : AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.hcj κ (IsCMField.complexConj K).toRingEquiv = κ.pow (-1) := AutomorphicRepresentationsGL.Hecke.hecke_cusp_injective (by
    rw [← LocalCoefficients.Lift.cusp_dual, ← e2]; exact (LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp _ κ).symm)
  rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, AutomorphicRepresentationsGL.dual_tw, hq, e1]

end DworkFamily.FiniteOrderTwist
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)

noncomputable section
namespace DworkFamily.FiniteOrderTwist
open PolarisedDeformation
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
variable {l n : ℕ} [Fact l.Prime] {K : Fld} [NumberField K]

theorem emb_of (ι : Ql l ≃+* ℂ) (τ : K →+* ℂ) : ∃ j : Qb →+* Ql l, rsC K (ι.toRingHom.comp j) = τ := by
  obtain ⟨ψ, hψ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
  refine ⟨ι.symm.toRingHom.comp ψ, RingHom.ext fun x => ?_⟩
  simpa using hψ x

theorem weight_twist_heckeChar (fK : Fd K) {π : Cusp K (Fin n)} {κ : Hecke K} {a} (w : π.Wt a) (h : ∀ τ, κ.cusp.inf τ = {0}) :
    (π.tw κ).Wt a := fun τ => by
  obtain ⟨_, -⟩ := fd_cm K fK
  refine ⟨(w τ).1, ?_⟩
  rw [da.inf_tw, h, (w τ).2]
  simp only [multisetSumset, Multiset.map_singleton, add_zero]
  exact (Multiset.bind_singleton _ fun a => a).trans (Multiset.map_id' _)

end DworkFamily.FiniteOrderTwist

end
end
