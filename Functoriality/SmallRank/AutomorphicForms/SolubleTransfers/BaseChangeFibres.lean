import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TowerTransfers
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.FrobeniusMatching
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.TwistIndependence
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Functoriality.SmallRank.Statements.CuspForms.SatakeForm
import Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace BaseChangeFibres₂
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [Algebra k k'] {d : ℕ} {t : G} {τ : k' ≃+* k'} {η : Hecke k}

theorem chr_pow {x : Pt} (f : Chr x) (n : ℕ) (u : x.Kˣ) (m : ℕ) (h : ((f u : ℂˣ) : ℂ) ^ m = 1) :
    (((f ^ (n : ℤ)) u : ℂˣ) : ℂ) ^ m = 1 := by
  have hz : (f ^ (n : ℤ)) u = f u ^ n := by
    show f u ^ (n : ℤ) = _
    rw [zpow_natCast]
  rw [hz, Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, h, one_pow]

theorem sat_cusp (I : AutomorphicTensorProduct.In) (χ : Hecke k) : ∀ᶠ v in cofinite, (χ.cusp.loc v).Sph ∧
    AutomorphicTensorProduct.sat (χ.cusp.loc v) = {(lch χ v (SymplecticTransfer.unif v) : ℂ)} := by
  have e := TotallyRealFunctoriality.eventually_satake_twist I.glob χ ({cf (Hecke.one k).cusp one_pos} : Isob k)
  filter_upwards [e, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob (cf χ.cusp one_pos : CF k)] with v a b
  refine ⟨b, ?_⟩
  have o := (one_sat I.glob (k := k) v).2
  have e1 : twI χ ({cf (Hecke.one k).cusp one_pos} : Isob k) = {cf χ.cusp one_pos} := by
    simp only [twI, Multiset.map_singleton]
    congr 1
    exact Subtype.ext (by show (⟨1, _⟩ : Σ n : ℕ, Cusp k (Fin n)) = _; rw [show ((cf (Hecke.one k).cusp one_pos : CF k).f) = (Hecke.one k).cusp from rfl, Hecke.one_tw])
  rw [e1] at a
  simp only [satI, Multiset.singleton_bind] at a
  have o' : AutomorphicTensorProduct.sat ((cf (Hecke.one k).cusp one_pos : CF k).f.loc v) = {1} := o
  rw [o'] at a
  simpa using a


theorem model (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (hAC : CyclicInductionAndBaseChange) (hP : PlaceDictionary₃) (hi : RamanujanSelberg.Inc k k') (ha : Adm k) (C : CycExt k k' d t τ η)
    (hd : d.Prime) (p p' : UC k) (r : UC k') (h1 : E1.BU p r) (h2 : E1.BU p' r) :
    ∃ (x : UC k) (c : AutomorphicTensorProduct.Pl k → ℂ), x.1.1 = 1 ∧ (∀ᶠ v in cofinite, RamanujanSelberg.sph x v ∧ RamanujanSelberg.sat x v = {c v}) ∧
      (∀ᶠ v in cofinite, RamanujanSelberg.sat p' v = (RamanujanSelberg.sat p v).map (c v * ·)) ∧
      ∀ᶠ w : AutomorphicTensorProduct.Pl k' in cofinite, c (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  obtain ⟨-, -, -, -, -, -, f5⟩ := hAC k k' d t τ η C hd ha
  obtain ⟨p1, -, -, -, -⟩ := hP k k' C.le hi
  obtain ⟨j, hj⟩ := f5 _ _ _ (E1.unit_one p) (E1.unit_one p') (E1.unit_one r)
    ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h1) ((E1.baseChange_iff_weakBaseChange T C.le p1).1 h2)
  refine ⟨⟨⟨1, (η.pow j).cusp⟩, one_pos, BaseChangeAndInduction.Ar.unitary_cyclicChar_pow C hd j⟩, fun v => (lch (η.pow j) v (SymplecticTransfer.unif v) : ℂ), rfl,
    sat_cusp I (η.pow j), ?_, ?_⟩
  · filter_upwards [TotallyRealFunctoriality.eventually_satake_twist I.glob (η.pow j) {TotallyRealFunctoriality.ofUnitaryCusp p}] with v e
    rw [← hj, E1.satake_singleton_ofUnitaryCusp₂, E1.satake_singleton_ofUnitaryCusp₂] at e
    rw [e]
    exact Multiset.map_congr rfl fun z _ => mul_comm _ _
  · have o : ∀ {l : Fld} [NumberField l] (v : AutomorphicTensorProduct.Pl l), satI ({TotallyRealFunctoriality.ofUnitaryCusp (UC.one l)} : Isob l) v = {1} := fun v => by
      rw [E1.satake_singleton_ofUnitaryCusp₂]; exact (one_sat I.glob v).2
    have w0 : WBC C.le {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)} {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k')} := Eventually.of_forall fun w => by
      rw [o, o]; simp
    have q := ((I.p1 k k' d t τ η C hd _ _ _ _ (E1.unit_one (UC.one k)) (E1.unit_one (UC.one k))
      (E1.unit_one (UC.one k')) (E1.unit_one (UC.one k'))).1 w0).2.1
    filter_upwards [q, E1.ev_under (E := k') (TotallyRealFunctoriality.eventually_satake_twist I.glob η {TotallyRealFunctoriality.ofUnitaryCusp (UC.one k)})] with w a b
    rw [(p1 w).1, (p1 w).2, b, o, o] at a
    simp only [Multiset.map_singleton, one_mul] at a
    have e := Multiset.singleton_inj.1 a
    rw [BaseChangeAndInduction.localCharacter_zpow]
    exact chr_pow _ j _ _ e.symm
end
end BaseChangeFibres₂
end SolubleTowers
end
end
section
open NumberField Filter IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC IsCusp SCusp blk
open RamanujanSelberg
open RamanujanSelberg.RamificationInertiaTransport (oi)
namespace BaseChangeFibres₂
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem ex_over (v : Pl F) : ∃ w : Pl E, w.under (𝓞 F) = v := by
  obtain ⟨Q, hm, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) v.asIdeal
  have hne : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  refine ⟨⟨Q, hm.isPrime, hne⟩, HeightOneSpectrum.ext ?_⟩
  exact hl.over.symm

theorem unr_of {f : Form F} {g : Form E} (h : IsWeakBaseChange f g) : IsAlmostEverywhereUnramifiedForm f := by
  filter_upwards [E1.ev_over h] with v a
  obtain ⟨w, hw⟩ := ex_over (E := E) v
  obtain ⟨b, hb, -⟩ := a w hw
  exact ⟨b, hw ▸ hb⟩
end
section
variable {f k F K : Type} [Field f] [NumberField f] [Field k] [NumberField k] [Field F] [NumberField F] [Field K]
  [NumberField K] [Algebra f k] [Algebra F K] (s : f ≃+* F) (σ : k ≃+* K)
  (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))
include hc
theorem tr (T : AutomorphicTransferInputs) (hM : ∀ (p p' : UC f) (r : UC k), E1.BU p r → E1.BU p' r →
    ∃ (x : UC f) (c : Pl f → ℂ), x.1.1 = 1 ∧ (∀ᶠ v in cofinite, sph x v ∧ sat x v = {c v}) ∧
      (∀ᶠ v in cofinite, sat p' v = (sat p v).map (c v * ·)) ∧
      ∀ᶠ w : Pl k in cofinite, c (w.under (𝓞 f)) ^ w.asIdeal.inertiaDeg (𝓞 f) = 1) : Fibres F K := by
  intro a a' g hb hb'
  obtain ⟨plF, hF, fwF, bwF⟩ := RamificationInertiaTransport.tr2 T.tr s
  obtain ⟨plK, hK, fwK, bwK⟩ := RamificationInertiaTransport.tr2 T.tr σ
  have hc' : ∀ x, σ.symm (algebraMap F K x) = algebraMap f k (s.symm x) := fun x => by
    apply σ.injective
    rw [hc, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  have hF' := E1.asIdeal_place_symm_eq_comap s plF hF
  have hK' := E1.asIdeal_place_symm_eq_comap σ plK hK
  have hu := RamificationInertiaTransport.under_placeTransport s σ hc plF plK hF hK
  have hfd : ∀ w : Pl K, (plK w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := fun w => by
    rw [hK]; exact RamificationInertiaTransport.f_eq s σ hc w
  obtain ⟨π, hd⟩ := E1.dn_ex T a
  obtain ⟨π', hd'⟩ := E1.dn_ex T a'
  obtain ⟨ρ, hr⟩ := E1.dn_ex T g
  obtain ⟨p, dp⟩ := fwF π
  obtain ⟨p', dp'⟩ := fwF π'
  obtain ⟨r, dr⟩ := fwK ρ
  have rp : E1.MatchedPlacesParameters plF π p := ⟨dp.hsph, dp.hsat⟩
  have rp' : E1.MatchedPlacesParameters plF π' p' := ⟨dp'.hsph, dp'.hsat⟩
  have rr : E1.MatchedPlacesParameters plK ρ r := ⟨dr.hsph, dr.hsat⟩
  have b1 := E1.baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' rp.symm rr.symm (E1.baseChange_of_isWeakBaseChange hd hr hb)
  have b2 := E1.baseChange_of_matchedPlacesParameters s.symm σ.symm hc' plF.symm plK.symm hF' hK' rp'.symm rr.symm (E1.baseChange_of_isWeakBaseChange hd' hr hb')
  obtain ⟨x, c, hn, hx, hm, hf⟩ := hM p p' r b1 b2
  obtain ⟨pl2, h2, bw⟩ := T.tr F f s.symm
  have hinv : ∀ v : Pl F, pl2 (plF v) = v := fun v => by
    apply HeightOneSpectrum.ext
    ext y
    rw [h2, hF, Ideal.mem_comap]
    have e : (oi s : 𝓞 f →+* 𝓞 F) (RingOfIntegers.mapRingHom (s.symm : F →+* f) y) = y :=
      RingOfIntegers.ext (by simp [oi])
    rw [e]
  obtain ⟨x', hn', -, hx'⟩ := bw x
  obtain ⟨χ, hχ, hs, -⟩ := T.up F x'
  have e1 : ∀ᶠ v : Pl F in cofinite, sph x' v ∧ sat x' v = {c (plF v)} := by
    refine (plF.injective.tendsto_cofinite.eventually hx).mono fun v q => ?_
    have h3 := hx' (plF v)
    rw [hinv] at h3
    exact ⟨h3.1.2 q.1, by rw [h3.2.1 q.1, q.2]⟩
  have e2 := plK.injective.tendsto_cofinite.eventually hf
  refine ⟨χ, hχ.trans (hn'.trans hn), ?_, ?_⟩
  · filter_upwards [E1.ev_under (E := K) e1, e2] with w q1 q2
    rw [hu, hfd] at q2
    exact ⟨_, q1.2 ▸ hs _ q1.1, q2⟩
  · filter_upwards [E1.formParametersMatchAE_of_unramified_ae hd (unr_of hb), E1.formParametersMatchAE_of_unramified_ae hd' (unr_of hb'), e1,
      plF.injective.tendsto_cofinite.eventually hm, E1.sph_ae T π, E1.sph_ae T π'] with v g1 g2 q1 q3 s1 s2
    refine ⟨_, c (plF v), g1, q1.2 ▸ hs _ q1.1, ?_⟩
    have e : (sat π v).map (c (plF v) * ·) = sat π' v := by rw [← rp.2 v s1, ← q3, rp'.2 v s2]
    rw [e]
    exact g2
end
end BaseChangeFibres₂
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical Pointwise
noncomputable section
namespace SolubleTowers
theorem fib (T : AutomorphicTransferInputs) (I : AutomorphicTensorProduct.In) (m : ModelsInAlgClosure) (hP : PlaceDictionary₃) (hC : CyclicInductionAndBaseChange) : ∀ (K K' : Type) [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'], Admissible K → IsGalois K K' → (Module.finrank K K').Prime → Fibres K K' := by
  intro K K' _ _ _ _ _ ha hG hp
  obtain ⟨k, k', _, _, _, s, σ, hle, hi, hc, -, hAd, -, hCy⟩ := m K K'
  obtain ⟨t, τ, η, C⟩ := hCy hG hp
  exact BaseChangeFibres₂.tr s σ hc T fun p p' r h1 h2 => BaseChangeFibres₂.model T I hC hP hi (hAd ha) C hp p p' r h1 h2
end SolubleTowers
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.SelfTwistTempered
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem pow_of_ker {Γ : Type} [Group Γ] (ψ χ : Γ →* ℂˣ) {m : ℕ} (hm : 0 < m) (hψ : ∀ g, ψ g ^ m = 1)
    (hk : ∀ g, ψ g = 1 → χ g = 1) : ∃ j : ℕ, χ = ψ ^ j := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have fin : Finite ψ.range := by
    have : (ψ.range : Set ℂˣ) ⊆ (rootsOfUnity m ℂ : Subgroup ℂˣ) := by
      rintro _ ⟨g, rfl⟩
      exact (mem_rootsOfUnity _ _).2 (hψ g)
    exact Set.finite_coe_iff.2 ((Set.finite_coe_iff.1 (inferInstanceAs (Finite (rootsOfUnity m ℂ)))).subset this)
  haveI : IsCyclic ψ.range := isCyclic_of_subgroup_isDomain
    ((Units.coeHom ℂ).comp ψ.range.subtype) (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨⟨_, g₀, rfl⟩, hg⟩ := IsCyclic.exists_generator (α := ψ.range)
  have o0 : 0 < orderOf (ψ g₀) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hψ g₀⟩)
  haveI : NeZero (orderOf (ψ g₀)) := ⟨o0.ne'⟩
  have pr : IsPrimitiveRoot ((ψ g₀ : ℂˣ) : ℂ) (orderOf (ψ g₀)) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf _)
  have c1 : ((χ g₀ : ℂˣ) : ℂ) ^ orderOf (ψ g₀) = 1 := by
    have : χ (g₀ ^ orderOf (ψ g₀)) = 1 := hk _ (by rw [map_pow, pow_orderOf_eq_one])
    rw [map_pow] at this
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  obtain ⟨j, -, hj⟩ := pr.eq_pow_of_pow_eq_one c1
  have hj' : χ g₀ = ψ g₀ ^ j := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hj.symm)
  refine ⟨j, MonoidHom.ext fun g => ?_⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg ⟨ψ g, g, rfl⟩)
  have hi' : ψ g₀ ^ i = ψ g := congrArg Subtype.val hi
  have e : χ g = χ g₀ ^ i := by
    have : χ (g * (g₀ ^ i)⁻¹) = 1 := hk _ (by rw [map_mul, map_inv, map_zpow, hi', mul_inv_cancel])
    rw [map_mul, map_inv, map_zpow, mul_inv_eq_one] at this
    exact this
  rw [MonoidHom.pow_apply, e, hj', ← hi', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
theorem exists_pow_eq_one_of_finiteLevel {k : Fld} [NumberField k] {ψ : Gal k →* ℂˣ} (fl : SolubleTowers.HasFiniteLevel₅ ψ) : ∃ m : ℕ, 0 < m ∧ ∀ g, ψ g ^ m = 1 := by
  obtain ⟨N, fN, hN⟩ := fl
  have := finiteIndex_gal_of_finiteDimensional N
  have : ((Gal N).subgroupOf (Gal k)).FiniteIndex := inferInstance
  have f2 : ψ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := (Gal N).subgroupOf (Gal k)) fun g hg => hN g hg
  exact ⟨ψ.ker.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, fun g => by
    rw [← map_pow]; exact Subgroup.pow_index_mem ψ.ker g⟩
theorem exStep (T : SolubleTowers.TwF) {k : Fld} [NumberField k] {ψ : Gal k →* ℂˣ} {χ : Hecke k} (fl : SolubleTowers.HasFiniteLevel₅ ψ) (a : IsArt ψ χ)
    (ne : ∃ g, ψ g ≠ 1) : ∃ (k₁ : Fld) (_ : NumberField k₁) (d : ℕ) (s : G) (σ : k₁ ≃+* k₁) (η : Hecke k) (j : ℕ),
      d.Prime ∧ CycExt k k₁ d s σ η ∧ η = χ.pow (j : ℤ) := by
  obtain ⟨K, st, hK⟩ := T.2.2.2.2.1 k ψ fl
  obtain ⟨n, tw⟩ := T.2.1 k K inferInstance st
  have fK : FiniteDimensional ℚ K := (T.1 n k K tw).2.1 inferInstance
  haveI : NumberField K := { to_finiteDimensional := fK }
  have hne : k ≠ K := by
    rintro rfl
    obtain ⟨g, hg⟩ := ne
    exact hg ((hK g).1 g.2)
  obtain ⟨k₁, _, d, s, σ, η, hd, C, hs1, -⟩ := T.2.2.1 k K st hne
  obtain ⟨χ₁, hk, ha⟩ := C.eta
  obtain ⟨m, hm, ho⟩ := exists_pow_eq_one_of_finiteLevel fl
  obtain ⟨j, rfl⟩ := pow_of_ker ψ χ₁ hm ho fun g hg => (hk g).2 (Gal_anti hs1.1 ((hK g).2 hg))
  obtain ⟨N, fN, hN⟩ := fl
  refine ⟨k₁, inferInstance, d, s, σ, η, j, hd, C, Hecke.ext' fun x => ?_⟩
  have := PotentialAutomorphyCyclicTowers.isArtinCharacter_zpow fN hN a (j : ℤ) x
  have e : ψ ^ (j : ℤ) = ψ ^ j := MonoidHom.ext fun g => by simp
  rw [e] at this
  rw [ha x, this]
end CyclicBaseChange.SelfTwistTempered
end
end
