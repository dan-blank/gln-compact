import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.IsobaricEigenvalues
import Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.OddDegreeImage
import Functoriality.SmallRank.AutomorphicForms.IsobaricTwists.Main
import Functoriality.SmallRank.AutomorphicForms.InductionCuspidality.TensorReducibility
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb isobaricInfinitesimalCharacter ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.hv hiding tI tw_stab hasFrobenius_of_weakBaseChange isobaricInner_tower_eq_relIndex_mul frobeniusEigenvalues_isobaric_sum dec frobeniusEigenvalues_isobaric_singleton hasFrobenius_of_isAttachedIntegerExponent frobeniusEigenvalues_eq_sum_of_eq_map attached_of_twist harrisField_normal_over_quadratic rel_c tr_W isUnitaryConjSelfDual_of_twist_conjHecke comm_cc regularAlgebraic_of_infChar_int_nodup
open HalfExponentBaseChange (sq tF sq_ne sq_add sq_two sq_pow isAttachedHalfExponent_iff)
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c n : ℕ} {L M : Fld} [NumberField L] [NumberField M] {σ : Fin c → G}
  {l : ℕ} [Fact l.Prime] {θ : G → (Ol l)ˣ} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {Φ : Set (Ideal Zb)}
  {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {B : Cusp L (Fin (n * c))} {ρ : Rep n (Ol l)}

lemma normal_of_harrisFields (har : HarrisFieldsEveryRank c L M M L σ) : da.Nor L M := fun g hg h hh => har.nor g (Gal_anti inf_le_left hg) h hh

theorem tr_W (har : HarrisFieldsEveryRank c L M M L σ) (I : TensorProductLifting.IsInd L M σ θ W) {g : G} (hg : g ∈ Gal L) (hn : g ∉ Gal M) :
    (W g).val.trace = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  refine (I g hg i i).trans (if_neg fun m => hn ?_)
  have := normal_of_harrisFields har _ (har.mem i).1 _ m
  simpa [mul_assoc] using this

theorem rel_c (har : HarrisFieldsEveryRank c L M M L σ) : (Gal M).relIndex (Gal L) = c := by
  have cos := har.rep
  let f : Fin c → Gal L ⧸ (Gal M).subgroupOf (Gal L) := fun j => QuotientGroup.mk ⟨σ j, (har.mem j).1⟩
  have bj : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun y => ?_⟩
    · have := QuotientGroup.eq.1 e
      rw [Subgroup.mem_subgroupOf] at this
      exact (cos _ (har.mem j).1).unique (by simpa using this) (by simp)
    · obtain ⟨⟨g, hg⟩, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨j, hj, -⟩ := cos g hg
      exact ⟨j, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hj)⟩
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_congr (Equiv.ofBijective f bj), Nat.card_fin]

lemma comm_cc [IsCMField M] (har : HarrisFieldsEveryRank c L M M L σ) {g : G} (hg : g ∈ Gal L) :
    (IsCMField.complexConj M).toRingEquiv * da.rs M g = da.rs M g * (IsCMField.complexConj M).toRingEquiv := by
  have Nk : da.Nor (kp L) M := har.nor
  have lk : kp L ≤ M := inf_le_left.trans har.le
  have m2 : ∀ {y}, y ∈ Gal L → y ∈ Gal (kp L) := fun h => Gal_anti inf_le_left h
  obtain ⟨j, hj, -⟩ := har.rep g hg
  have e1 : da.rs M g = da.rs M (σ j) := da.restrictAut_eq_of_mul_inv_mem Nk lk (m2 (har.mem j).1) (Nk.comm (m2 (inv_mem (har.mem j).1)) hj)
  obtain ⟨c₀, hc₀⟩ := ke.conj_ex
  have mc : c₀ ∈ Gal (kp L) := hu.conj_mem hc₀
  have e2 : da.rs M c₀ = (IsCMField.complexConj M).toRingEquiv := RingEquiv.ext fun x => Subtype.ext
    ((da.coe_rs_apply Nk mc x).trans (AutomorphicRepresentationsGL.La.cc_eq hc₀ x).symm)
  have sq : c₀ * c₀ = 1 := AutomorphicRepresentationsGL.La.complexConjugation_sq hc₀
  have ms := m2 (har.mem j).1
  have e3 := da.restrictAut_eq_one (har.real j c₀ hc₀)
  rw [da.restrictAut_mul₂ Nk (mul_mem (mul_mem (inv_mem ms) mc) ms) mc, da.restrictAut_mul₂ Nk (mul_mem (inv_mem ms) mc) ms,
    da.restrictAut_mul₂ Nk (inv_mem ms) mc, e2] at e3
  have e4 : da.rs M (σ j)⁻¹ = (da.rs M (σ j))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← da.restrictAut_mul₂ Nk (inv_mem ms) ms, inv_mul_cancel]; exact da.restrictAut_eq_one (one_mem _)
  have e5 : (IsCMField.complexConj M).toRingEquiv * (IsCMField.complexConj M).toRingEquiv = (1 : M ≃+* M) := by
    rw [← e2, ← da.restrictAut_mul₂ Nk mc mc, sq]; exact da.restrictAut_eq_one (one_mem _)
  rw [e4] at e3
  rw [e1]
  set γ := (IsCMField.complexConj M).toRingEquiv
  set τ := da.rs M (σ j)
  have e6 : τ⁻¹ * γ * τ = γ := by
    calc τ⁻¹ * γ * τ = τ⁻¹ * γ * τ * γ * γ := by rw [mul_assoc _ γ γ, e5, mul_one]
      _ = γ := by rw [e3, one_mul]
  calc γ * τ = τ * (τ⁻¹ * γ * τ) := by group
    _ = τ * γ := by rw [e6]

theorem regularAlgebraic_of_inf_eq_map_nodup {K : Fld} [NumberField K] (π : Cusp K (Fin n)) (hc : ∀ τ, Multiset.card (π.inf τ) = n)
    (h : ∀ τ, ∃ T : Multiset ℤ, T.Nodup ∧ π.inf τ = T.map fun z : ℤ => (z : ℂ) - ((n : ℂ) - 1) / 2) : π.IsRegularAlgebraic := by
  choose T nd eT using h
  have cT : ∀ τ, (T τ).card = n := fun τ => by rw [← hc τ, eT, Multiset.card_map]
  let l := fun τ => (T τ).sort (· ≤ ·)
  have ll : ∀ τ, (l τ).length = n := fun τ => by simp [l, cT]
  let z : (K →+* ℂ) → Fin n → ℤ := fun τ i => (l τ).get (Fin.cast (ll τ).symm i)
  have sm : ∀ τ, StrictMono (z τ) := fun τ => by
    have : (l τ).Pairwise (· < ·) := by
      have p := Multiset.pairwise_sort (T τ) (· ≤ ·)
      have d : (l τ).Nodup := by
        have := Multiset.coe_nodup.1 (by rw [Multiset.sort_eq]; exact nd τ : ((l τ : List ℤ) : Multiset ℤ).Nodup)
        exact this
      exact (p.and d).imp fun ⟨a, b⟩ => lt_of_le_of_ne a b
    intro a b hab
    exact (List.pairwise_iff_get.1 this) _ _ (by simpa using hab)
  refine ⟨fun τ i => -z τ i + i, fun τ => ⟨?_, ?_⟩⟩
  · intro i j hij
    have := UnitaryTraceFormula.TwistInfinitesimalCharacter.strict_gap (z τ) (sm τ) ((j : ℕ) - i) i j (by have : (i : ℕ) ≤ j := hij; omega)
    have h2 : (i : ℕ) ≤ j := hij
    simp only
    push_cast [h2] at this
    linarith
  · have : T τ = Finset.univ.val.map (z τ) := by
      rw [Fin.univ_val_map]
      conv_lhs => rw [← Multiset.sort_eq (T τ) (· ≤ ·)]
      congr 1
      refine List.ext_get ?_ fun i h1 h2 => ?_
      · simpa [l] using cT τ
      · simp only [z, l, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
    rw [eT, this, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [AutomorphicRepresentationsGL.rhoB, Function.comp_def]
    push_cast
    ring

end AutomorphyLifting.E.IsobaricFrobeniusEigenvalues
end
end
section

open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass eulerPolynomial₂)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphyLifting.X.BaseChangeMembersRegular
open AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
open PolarisedDeformation.da AutomorphyLifting.CommutingMatrixReducibility AutomorphyLifting.CuspidalInductionTower
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}

lemma nodup_inf_of_regularAlgebraic {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraic) (τ : K →+* ℂ) :
    (π.inf τ).Nodup ∧ ∀ x ∈ π.inf τ, ∃ k : ℤ, x = k - ((n : ℂ) - 1) / 2 := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨an, e⟩ := ha τ
  rw [e]
  refine ⟨Multiset.Nodup.map (fun i j hij => ?_) Finset.univ.nodup, fun x hx => ?_⟩
  · have e1 : ((a τ i : ℂ) - (i : ℕ)) = (a τ j : ℂ) - (j : ℕ) := by
      simp only [AutomorphicRepresentationsGL.rhoB] at hij
      linear_combination -hij
    have e2 : a τ i - ((i : ℕ) : ℤ) = a τ j - ((j : ℕ) : ℤ) := by exact_mod_cast e1
    rcases lt_trichotomy i j with q | q | q
    · have := an q.le
      have q' : (i : ℕ) < j := q
      omega
    · exact q
    · have := an q.le
      have q' : (j : ℕ) < i := q
      omega
  · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    refine ⟨((i : ℕ) : ℤ) - a τ i, ?_⟩
    simp only [AutomorphicRepresentationsGL.rhoB]
    push_cast
    ring

lemma regularAlgebraic_of_nodup_inf [IsTotallyComplex K] (π : Cusp K (Fin n))
    (h : ∀ τ, (π.inf τ).Nodup ∧ ∀ x ∈ π.inf τ, ∃ k : ℤ, x = k - ((n : ℂ) - 1) / 2) : π.IsRegularAlgebraic := by
  refine IsobaricFrobeniusEigenvalues.regularAlgebraic_of_inf_eq_map_nodup π (PolarisedDeformation.hv.inf_card π) fun τ => ?_
  obtain ⟨nd, ex⟩ := h τ
  let r : ℂ → ℤ := fun s => Classical.epsilon fun z : ℤ => s = z - ((n : ℂ) - 1) / 2
  have eS : π.inf τ = ((π.inf τ).map r).map fun z : ℤ => (z : ℂ) - ((n : ℂ) - 1) / 2 := by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id (π.inf τ)]
    exact Multiset.map_congr rfl fun s hs => Classical.epsilon_spec (p := fun z : ℤ => s = z - ((n : ℂ) - 1) / 2) (ex s hs)
  refine ⟨_, ?_, eS⟩
  rw [eS] at nd
  exact Multiset.Nodup.of_map _ nd

lemma mem_sumM {s t : Multiset ℂ} {x : ℂ} : x ∈ multisetSumset s t ↔ ∃ a ∈ s, ∃ b ∈ t, x = a + b := by
  simp only [multisetSumset, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

lemma exists_intCast_of_mem_wD {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {e : ℕ} {w : HodgeTateWeightFamily l} {φ : Qb →+* ℂ} {x : ℂ}
    (h : x ∈ wD ι e w φ) : ∃ k : ℤ, x = k := by
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 h
  exact ⟨_, rfl⟩

lemma sph_smul {A : Cusp K (Fin n)} {P : Ideal Zb} (hP : P.IsMaximal) (s : Sph A P) {g : G} (hg : g ∈ Gal K) :
    Sph A (g • P) := by
  obtain ⟨_, s⟩ := s
  have hQ := WeilDeligneTheory.smul_max hP g
  refine ⟨hQ, ?_⟩
  rw [pt_smul P hP hg hQ]
  exact s

theorem aiW (S : Sp) {c : ℕ} {σ : Fin c → G} {A₀ : Cusp K (Fin n)} {A : Cusp K' (Fin n)} {χ : Cusp K' (Fin 1)}
    (fK : Fd K) (t : FieldTower₃ K K') (N : Nor K K') (h1 : ∀ j, σ j ∈ Gal K) (h2 : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal K')
    (uA₀ : A₀.Unitary) (uA : A.Unitary) (uχ : χ.Unitary) (b : IsWeakBaseChangeOf A₀ A)
    (sg : ∀ (h : K ≤ K') (hn : 0 < n) (κ : Hecke K') (B : Isob K), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      IsWeakAutomorphicInduction h {cf (A.tw κ) hn} B → B.card = 1) :
    ∃ B : Cusp K (Fin (n * c)), B.Unitary ∧ (IsUnitaryConjSelfDual A → IsUnitaryConjSelfDual χ → IsUnitaryConjSelfDual B) ∧
      (∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (e' : ℤ) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)), PolarisedDeformation.IsAttachedIntegerExponent χ ι e' (c1 θ) →
        TensorProductLifting.IsInd K K' σ θ W → IsRep (Gal K) W → ∀ e ρ, IsAttachedHalfExponent A₀ ι e ρ → IsAttachedHalfExponent B ι (e + 2 * e') (tn ρ W)) ∧
      (∀ φ : Qb →+* ℂ, B.inf (rsC K φ) = ∑ j, multisetSumset (A₀.inf (rsC K φ)) (χ.inf (rsC K' (φ.comp (σ j : Qb →+* Qb))))) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (Ine P ⊓ Gal K ≤ Gal K' → (∀ g ∈ Gal K, Sph A (g • P) ∧ Sph χ (g • P)) → Sph B P) ∧
        (loc K P ≤ Gal K' → ∀ s (β : Fin s → ℕ), HasParahoricFixedVector A₀ P β → (∀ g ∈ Gal K, Sph χ (g • P)) →
          HasParahoricFixedVector B P fun j => c * β j) := by
  obtain ⟨h, hn, b⟩ := b
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ
  have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 uχ
  have uX := unit_one (hn := hn) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A κ uκ uA)
  have fx := fun g hg => conj_eq_self_of_weakBaseChange S N uA b (g := g) hg
  obtain ⟨B, I⟩ := exists_isAI_of_tower S t h N _ uX
  have R := reps_inv h1 h2
  let κ' := fun j => hcj κ (rs K' (σ j)⁻¹)
  have uκ' : ∀ j, BaseChangeAndInduction.UH (κ' j) := fun j x => uκ _
  have ecj : ∀ j, cjI (rs K' (σ j)⁻¹) {cf (A.tw κ) hn} = {cf (A.tw (κ' j)) hn} := fun j => by
    rw [show cjI _ {cf (A.tw κ) hn} = {cf ((A.tw κ).cj _) hn} from rfl, AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.cusp_conj_twist, fx _ (inv_mem (h1 j))]
  have bc := I.wbc N R
  simp only [ecj] at bc
  have uB' : AutomorphicTensorProduct.Unit (∑ j, ({cf (A.tw (κ' j)) hn} : Isob K')) :=
    unit_sum _ fun j _ => unit_one (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A _ (uκ' j) uA)
  obtain ⟨hB, B, rfl⟩ := one_of (sg h hn κ B rfl I.u I.ai) (N := n * c) (by
    rw [← ((S.wops K K' h B B _ 0).2 bc).2.1, AutomorphicTensorProduct.rank, multiset_map_finset_sum₂₃, Multiset.sum_sum]; simp [mul_comm])
  have uB : B.Unitary := I.u _ (Multiset.mem_singleton_self _)
  have hc : 0 < c := Nat.pos_of_mul_pos_left hB
  have up := spherical_and_infinitesimal_up_tower S t h _ _ (unit_one uA₀) (unit_one uA) b
  refine ⟨B, uB, csd_of_isWeakInduction S fK uB I.ai, fun l _ ι e' θ W aχ iW rW e ρ aρ => ?_, fun φ => ?_,
    fun P hP => ⟨fun i H => ⟨hP, I.sph P hP i (fun g hg Q hQ e π m => ?_) _ (Multiset.mem_singleton_self _)⟩,
      fun sp s β ⟨_, β', b1, b2, f⟩ H => ?_⟩⟩
  · obtain ⟨T, J⟩ := exists_isAI_of_tower S t h N _ (unit_one (hn := one_pos) uχ)
    have f := fr_ind S N h1 h2 iW rW aχ J.ai (J.wbc N R)
    have sa := eventually_satake_induction_eq_tensor S b I.ai J.ai
    obtain ⟨r, -, f'⟩ := HalfExponentBaseChange.isAttachedHalfExponent_iff.1 aρ
    have rt := ka.isRep_tensorRep r rW
    refine HalfExponentBaseChange.isAttachedHalfExponent_iff.2 ⟨rt, ka.sph_AE B, (AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps _ l K ι _ _ inferInstance (AutomorphicRepresentationsGL.isRep_genericFibre rt) (ka.hasFrobenius_tensorRep f' f)).2.1 _
      ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance sa).mono fun P hP e1 => ?_)⟩
    have e1 : satI _ (pt K P hP).v = AutomorphicTensorProduct.tens (satI _ (pt K P hP).v) (satI T (pt K P hP).v) := e1 hP
    rw [ka.satake_isobaric_singleton, ka.satake_isobaric_singleton] at e1
    have := hP
    rw [tI, HalfExponentBaseChange.tF, HalfExponentBaseChange.tF, dif_pos hP, dif_pos hP, dif_pos hP, ka.tens_map, e1, HalfExponentBaseChange.sq_add K hP, HalfExponentBaseChange.sq_two]
  · obtain ⟨_, -⟩ := fd_cm K' (ke.fieldTower_isUnramifiedCMField_and_le t fK).1
    have := I.inf (rsC K φ)
    rw [sum_emb h h1 h2] at this
    refine ((Multiset.singleton_bind _ _).symm.trans this).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine ((Multiset.singleton_bind _ _).trans (inf_tw A κ _)).trans (congrArg (multisetSumset · _) ?_)
    refine ((Multiset.singleton_bind _ _).symm.trans (up.1 _)).trans ((Multiset.singleton_bind _ _).trans ?_)
    exact congrArg A₀.inf (RingHom.ext fun x => congrArg φ (mem_Gal.1 (h1 j) _ x.2))
  · subst e
    rw [Multiset.mem_singleton.1 m]
    exact (sph_tw (H g hg).1.2 (H g hg).2.2).1
  · refine ⟨hP, repeatBlocks hc β', b1, fun j => by rw [size_repeatBlocks, b2], ?_⟩
    obtain ⟨e, te, g⟩ := support_baseChange_tower_of_split S t h P hP sp
    have un : ∀ j, ∃ z, lch (κ' j) (pt K' P hP).v = nu _ z := fun j => by
      have hQ := WeilDeligneTheory.smul_max hP (σ j)⁻¹
      obtain ⟨_, -, -, -, q⟩ := isobaricConj_local_support S _ (below_restrictAut_smul_place N (inv_mem (h1 j)) P hP hQ)
      have := (q {cf κ.cusp one_pos}).2 (fun π m => Multiset.mem_singleton.1 m ▸ (H _ (inv_mem (h1 j))).2) _
        (Multiset.mem_singleton_self _)
      rw [show (cf ((cf κ.cusp one_pos).f.cj _) _).f = κ.cusp.cj _ from rfl, LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
      exact (sph_tw this this).2
    choose z hz using un
    refine par_sum S hn hc uA₀ (z := z) (fun j u => ?_) (Multiset.map_injective (BaseChangeAndInduction.pull_inj e.symm) ?_) f
    · rw [← BaseChangeAndInduction.nu_pull te, ← hz]; exact BaseChangeAndInduction.norm_localCharacter_eq_one (uκ' j) _ _
    · have e1 := g _ _ I.u uB' bc
      have e2 := g _ _ (unit_one uA₀) (unit_one uA) b
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at e1 e2
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅] at e2
      refine e1.symm.trans ?_
      rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_finset_sum, multiset_map_finset_sum₂₃]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [support_isobaric_singleton_twist, show supp (localComponentClass A _) = _ from e2, hz, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun x _ => by
        simp only [Function.comp, BaseChangeAndInduction.tw_pull, BaseChangeAndInduction.nu_pull te.symm]

theorem indW_of_inS_at_up (I : PolarisedDeformation.IsobaricInputs) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.X.AbelianAutomorphicInductionAnyWeight := by
  intro l n c e' _ L M _ _ σ ι w θ W χ A ρ har fil hn hcsd hra hatt hee hinf irrM
  have S : da.Sp := I.sp
  have tw : FieldTower₃ L M := har.twr
  have fdL := har.fdL
  have le : L ≤ M := har.le
  have N : da.Nor L M := fun g hg x hx => by
    have := mul_mem (har.comm g hg x (Gal_anti le hx)) hx
    simpa [mul_assoc] using this
  have hAu : A.Unitary := hcsd.1
  have h1 : ∀ j, σ j ∈ Gal L := fun j => (har.mem j).1
  have h2 := har.rep
  obtain ⟨A₁, uA₁, b1⟩ := ((hAt l n L ι A _ ρ).2 hn hAu hatt).2.2.2.2.2.2 M tw irrM
  have UA1 := hUp n L M A A₁ fdL tw hAu uA₁ b1
  obtain ⟨bb, hbb⟩ := fil.inf
  have hb1 : ∀ ψ, χ.inf (rsC M ψ) = {bb ψ} := fun ψ => (hbb ψ).1
  have sing : ∀ (h : L ≤ M) (hn : 0 < n) (κ : Hecke M) (B : AutomorphicTensorProduct.Isob L), κ.cusp = χ → AutomorphicTensorProduct.Unit B →
      AutomorphicTensorProduct.IsWeakAutomorphicInduction h {cf (A₁.tw κ) hn} B → B.card = 1 := by
    rintro h hn' κ B rfl uB ai
    have uκ : BaseChangeAndInduction.UH κ := κ.unitary_iff.1 fil.conjSelfDual₂.1
    have uΨ := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary A₁ κ uκ uA₁
    refine card_one S I.desc (cf (A₁.tw κ) hn') (da.unit_one uΨ) tw h N (fun φ => ?_) B uB ai
    obtain ⟨_, -⟩ := fd_cm M har.fdM
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L Φ = φ := RingHom.ext hΦ
    rw [← e1, da.sum_emb h h1 h2]
    have t : ∀ j, BaseChangeAndInduction.isobaricInfinitesimalCharacter {cf (A₁.tw κ) hn'} (rsC M (Φ.comp (σ j : Qb →+* Qb))) =
        multisetSumset (A.inf (rsC L Φ)) {bb (Φ.comp (σ j : Qb →+* Qb))} := fun j => by
      refine ((Multiset.singleton_bind _ _).trans (da.inf_tw A₁ κ _)).trans ?_
      rw [hb1, UA1.2.2.1]
      exact congrArg (multisetSumset · _) (congrArg A.inf (RingHom.ext fun x => congrArg Φ (mem_Gal.1 (h1 j) _ x.2)))
    simp_rw [t]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2]
    exact hinf Φ
  obtain ⟨B, -, cB, aB, iB, sB⟩ := aiW S fdL tw N h1 h2 hAu uA₁ fil.conjSelfDual₂.1 b1 sing
  have attB : IsAttachedHalfExponent B ι (hf (n * c)) (tn ρ W) := by
    have := aB l ι e' θ W fil.att fil.ind fil.rep _ ρ hatt
    rwa [show hf n + 2 * (e' : ℤ) = hf (n * c) by simp only [hf]; omega] at this
  have infB : ∀ φ, B.inf (rsC L φ) = multisetSumset (A.inf (rsC L φ)) (wD ι e' w φ) := fun Φ => by
    rw [iB Φ]
    simp_rw [hb1]
    rw [hi.sum_multisetSumset_singleton, (hbb Φ).2]
  obtain ⟨_, -⟩ := fd_cm L fdL
  have raB : B.IsRegularAlgebraic := by
    refine regularAlgebraic_of_nodup_inf B fun τ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb τ
    have e1 : rsC L Φ = τ := RingHom.ext hΦ
    rw [← e1, infB Φ]
    refine ⟨hinf Φ, fun x hx => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sumM.1 hx
    obtain ⟨k, rfl⟩ := (nodup_inf_of_regularAlgebraic hra _).2 a ha
    obtain ⟨k', rfl⟩ := exists_intCast_of_mem_wD hb
    refine ⟨k + k' + e', ?_⟩
    have : ((n * c : ℕ) : ℂ) = (n : ℂ) + 2 * (e' : ℂ) := by rw [← hee]; push_cast; ring
    rw [this]
    push_cast
    ring
  refine ⟨B, cB (UA1.2.1 hcsd) fil.conjSelfDual₂, raB, infB, attB, fun P hP => ⟨fun sA => ?_, fun lc s β pA => ?_⟩⟩
  · refine (sB P hP).1 (fil.out P hP (by simp)).2.1 fun g hg => ?_
    have hgP := WeilDeligneTheory.max_smul g hP
    exact ⟨(UA1.2.2.2.2.2.2 _).2.1 (sph_smul hP sA hg), (fil.out _ hgP (by simp)).1⟩
  · exact (sB P hP).2 lc s β pA fun g _ => (fil.out _ (WeilDeligneTheory.max_smul g hP) (by simp)).1

end AutomorphyLifting.X.BaseChangeMembersRegular
end
end
section

namespace AutomorphyLifting.X
theorem indW_of_inS (I : PolarisedDeformation.IsobaricInputs) (hAt : E.At) (hUp : PolarisedDeformation.K.Up) : AutomorphyLifting.X.AbelianAutomorphicInductionAnyWeight := BaseChangeMembersRegular.indW_of_inS_at_up I hAt hUp
end AutomorphyLifting.X
end
