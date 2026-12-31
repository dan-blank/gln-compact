import ArtinConjecture.GaloisFields.HeckeAlgebras.SmallOperators.LatticeAndPointsDefs
import ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.RamakrishnanLemma
import ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.NormCharacters
import ArtinConjecture.GaloisFields.AutomorphicForms.Twists.SatakeParameters
import Functoriality.SmallRank.Assembly.CuspForms.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.sm2_L1

variable {K : Type} [Field K] [NumberField K]

theorem unif (v : RamanujanSelberg.Pl K) : RamanujanSelberg.Unif v (ArtinGalois.SmallHeckeOperators.SphericalHeckeElement.ϖ v) := Classical.epsilon_spec (RamanujanSelberg.hkL K 1 v).2.2.1

theorem heckeCharacterExtension_det_jFin (v : RamanujanSelberg.Pl K) (g : GL (Fin 1) (v.adicCompletion K)) :
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (GeneralLinearGroup.det g) := by
  set d := GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g)
  have hd : (d : RamanujanSelberg.Ad K) = ((1 : InfiniteAdeleRing K) + 0,
      1 + RestrictedProduct.single (fun w : RamanujanSelberg.Pl K => w.adicCompletionIntegers K) v ((GeneralLinearGroup.det g).val - 1)) := by
    simp only [d, RamanujanSelberg.finitePlaceEmbedding, ArtinGaloisProofs.e_tw.det_emb]
    rfl
  have h1 : (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 d).1 = 1 := Units.ext (by show (d : RamanujanSelberg.Ad K).1 = 1; rw [hd]; exact add_zero _)
  refine Prod.ext ?_ (Units.ext ?_)
  · show ArtinGaloisProofs.HeckeCharacterExtension₂.e3 (ArtinGaloisProofs.HeckeCharacterExtension₂.e1 d).1 = 1
    rw [h1, map_one]
  · show (d : RamanujanSelberg.Ad K).2 = AutomorphicRepresentationsGL.upd v 1 (GeneralLinearGroup.det g).val
    refine AutomorphicRepresentationsGL.ext_ev fun w => ?_
    rw [hd]
    by_cases h : w = v
    · subst h
      rw [AutomorphicRepresentationsGL.ev_update_self]
      show (1 : w.adicCompletion K) + RestrictedProduct.single _ w _ w = _
      rw [RestrictedProduct.single_eq_same, add_sub_cancel]
    · rw [AutomorphicRepresentationsGL.ev_update_ne h]
      show (1 : w.adicCompletion K) + RestrictedProduct.single _ v _ w = _
      rw [RestrictedProduct.single_eq_of_ne _ _ h, add_zero, map_one]

theorem det_jFin_dia (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) :
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 x))) = AutomorphicRepresentationsGL.localIdeleEmbedding₂ v x := by
  rw [heckeCharacterExtension_det_jFin, ArtinGaloisProofs.e_tw.det_diagonal_embedding]

section char
variable {X : AutomorphicRepresentationsGL.IdeleGroup₃ K →* ℂˣ} (hc : Continuous X) (hr : ∀ a, X (AutomorphicRepresentationsGL.principalIdele₂ K a) = 1)
  (hn : ∀ x, ‖(X x : ℂ)‖ = 1)

def xc : AutomorphicRepresentationsGL.IdeleGroup₃ K →* Circle where
  toFun z := ⟨(X z : ℂ), mem_sphere_zero_iff_norm.2 (hn z)⟩
  map_one' := by apply Circle.ext; simp
  map_mul' x y := Circle.ext (show ((X (x * y) : ℂˣ) : ℂ) = (X x : ℂ) * (X y : ℂ) by rw [map_mul, Units.val_mul])

def cc (t : ℝ) : (RamanujanSelberg.Ad K)ˣ →* Circle where
  toFun d := xc hn (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ d) * ArtinGaloisProofs.InducedDatumPositivePairing.nc t d
  map_one' := by simp
  map_mul' x y := by rw [map_mul ArtinGaloisProofs.HeckeCharacterExtension₂.Φ, map_mul, map_mul, mul_mul_mul_comm]

include hc hr in
theorem heckeCondition_normTwist (t : ℝ) : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ (cc hn t) := by
  refine ⟨Continuous.mul (Continuous.subtype_mk ((Units.continuous_val.comp hc).comp
    ArtinGaloisProofs.HeckeCharacterExtension₂.Φ.toHomeomorph.continuous) _) (ArtinGaloisProofs.InducedDatumPositivePairing.hk_norm_character t).1, fun y => ?_⟩
  apply Circle.ext
  show (X (ArtinGaloisProofs.HeckeCharacterExtension₂.Φ _) : ℂ) * (ArtinGaloisProofs.InducedDatumPositivePairing.nc t _ : ℂ) = 1
  rw [(ArtinGaloisProofs.InducedDatumPositivePairing.hk_norm_character t).2 y]
  erw [ArtinGaloisProofs.HeckeCharacterExtension₂.Φ_rat]
  simp [hr]

include hc hr in
theorem cc_sat (t : ℝ) : ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ ϖ, RamanujanSelberg.Unif v ϖ →
    RamanujanSelberg.Sat v (ArtinGaloisProofs.HeckeCharacterOfForm.toG (cc hn t)) {(X (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v ϖ) : ℂ) * (RamanujanSelberg.q v : ℂ) ^ ((t : ℂ) * Complex.I)} := by
  filter_upwards [ArtinGaloisProofs.HeckeCharacterOfForm.spherical_formOfCharacter (heckeCondition_normTwist hc hr hn t)] with v hv ϖ hϖ
  obtain ⟨a, ha⟩ := hv
  obtain ⟨z, rfl⟩ := Multiset.card_eq_one.1 ha.1
  have h := ha.2.2 ϖ hϖ 1 le_rfl 1
  rw [ArtinGaloisProofs.e_tw.hecke_one ha.2.1, one_mul] at h
  have e : (X (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v ϖ) : ℂ) * (RamanujanSelberg.q v : ℂ) ^ ((t : ℂ) * Complex.I) = z := by
    have h' : ((cc hn t (GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal (n := 1) 1 ϖ)))) : ℂ) = z := by
      simpa [ArtinGaloisProofs.HeckeCharacterOfForm.toG, Multiset.esymm, Multiset.powersetCard_one] using h
    rw [← h']
    show _ = (X _ : ℂ) * (Circle.exp _ : ℂ)
    rw [Circle.coe_exp, ArtinGaloisProofs.InducedDatumPositivePairing.ideleNorm_det_finiteEmbedding, ArtinGaloisProofs.e_tw.det_diagonal_embedding, SymplecticTransfer.norm_of_val v hϖ, det_jFin_dia]
    have hq : (0 : ℝ) < RamanujanSelberg.q v := one_pos.trans (ArtinGaloisProofs.InducedDatumPositivePairing.one_lt_residueCardinality v)
    rw [show SymplecticTransfer.qv v ^ (-1 : ℤ) = (RamanujanSelberg.q v)⁻¹ from zpow_neg_one _, Real.log_inv,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hq.ne'), ← Complex.ofReal_log hq.le]
    congr 2
    push_cast
    ring
  rwa [e]

include hc hr hn in
theorem twist_ex (f : RamanujanSelberg.Form K) (t : ℝ) : ∃ φ : RamanujanSelberg.G K f.n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∀ a, RamanujanSelberg.Sat v f.φ a → RamanujanSelberg.Sat v φ
      (a.map fun z => (X (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (ArtinGalois.SmallHeckeOperators.SphericalHeckeElement.ϖ v)) : ℂ) * (RamanujanSelberg.q v : ℂ) ^ ((t : ℂ) * Complex.I) * z) := by
  refine ⟨_, ArtinGaloisProofs.e_tw.cusp_twist (ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (heckeCondition_normTwist hc hr hn t)) f.cusp, ?_⟩
  filter_upwards [cc_sat hc hr hn t] with v hv a ha
  exact ArtinGaloisProofs.e_tw.sat_twist _ ha (hv _ (unif v))

end char

end ArtinGaloisProofs.sm2_L1
