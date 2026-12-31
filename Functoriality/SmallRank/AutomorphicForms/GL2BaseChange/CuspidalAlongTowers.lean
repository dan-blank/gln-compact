import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StabilizerField
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.KillingTameCharacters
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
import Functoriality.SmallRank.Curves.MoretBailly.CongruentUnits
import Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.SatakeForm
import Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
structure IsExactBaseChange₄ {K N : Fld} [NumberField K] [NumberField N] (h : K ≤ N) (a : CF K) (b : CF N) : Prop where
  unit : b.f.Unitary
  rk : b.rk = a.rk
  wbc : WBC h {a} {b}
  up : ∀ w, SphI {a} (und h w) → SphI {b} w ∧ satI {b} w = (satI {a} (und h w)).map (· ^ fd h w)
  inf : ∀ φ, isobaricInfinitesimalCharacter {b} φ = isobaricInfinitesimalCharacter {a} (φ.comp (incl h))
  dn : ∀ w, SplitIn h (und h w) → fd h w = 1 ∧ (SphI {b} w → SphI {a} (und h w))
theorem le_of_map {α β : Type} (f : α → β) (X : Multiset α) : ∀ A : Multiset β, A ≤ X.map f → ∃ U, U ≤ X ∧ U.map f = A := by
  induction X using Multiset.induction_on with
  | empty =>
    intro A h
    exact ⟨0, le_rfl, by simpa using (Multiset.le_zero.1 (by simpa using h)).symm⟩
  | cons a X ih =>
    intro A h
    rw [Multiset.map_cons] at h
    by_cases m : f a ∈ A
    · obtain ⟨A', rfl⟩ := Multiset.exists_cons_of_mem m
      obtain ⟨U, u, e⟩ := ih A' ((Multiset.cons_le_cons_iff _).1 h)
      exact ⟨a ::ₘ U, (Multiset.cons_le_cons_iff _).2 u, by simp [e]⟩
    · obtain ⟨U, u, e⟩ := ih A ((Multiset.le_cons_of_notMem m).1 h)
      exact ⟨U, u.trans (Multiset.le_cons_self _ _), e⟩
section cyc
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem cyc_card (C : CycExt k k' d s σ η) (dp : d.Prime) (v : AutomorphicTensorProduct.Pl k) : (ov C.le v).card ≤ k.relfinrank k' := by
  rw [relfinrank_cyc C dp]
  by_cases hs : SplitIn C.le v
  · unfold SplitIn at hs; rw [ncard_places_above_eq_card_ov, relfinrank_cyc C dp] at hs; exact hs.le
  · obtain ⟨w', e⟩ := (AutomorphicTensorProduct.places k k' d s σ η C dp v).2.2.1.1 hs
    rw [e, Finset.card_singleton]; exact dp.one_lt.le
theorem unr_of_split (C : CycExt k k' d s σ η) (dp : d.Prime) {v : AutomorphicTensorProduct.Pl k} (hs : SplitIn C.le v) : UnrIn C.le v := by
  have e : {w | und C.le w = v} = (↑(ov C.le v) : Set (AutomorphicTensorProduct.Pl k')) := Set.ext fun _ => BaseChangeAndInduction.mem_placesOver₆.symm
  unfold UnrIn
  rw [e, finsum_mem_coe_finset, Finset.sum_congr rfl fun w hw => CMBaseChange.inertiaDeg_eq_one_of_splitIn C dp (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hs)]
  unfold SplitIn at hs
  rw [ncard_places_above_eq_card_ov] at hs
  simpa using hs
end cyc
theorem IsExactBaseChange₄.rfl' {K : Fld} [NumberField K] (h : K ≤ K) {a : CF K} (u : a.f.Unitary) : IsExactBaseChange₄ h a a := by
  have e : ∀ w, und h w = w := fun w => AutomorphicTensorProduct.placeUnder_refl₃ w
  have f : ∀ w, fd h w = 1 := fun w => AutomorphicTensorProduct.fd_refl h w
  refine ⟨u, rfl, Eventually.of_forall fun w => ?_, fun w s => ?_, fun φ => ?_, fun w _ => ?_⟩
  · simp [e, f]
  · rw [e] at s; simp [s, e, f]
  · congr 1
  · rw [e]; exact ⟨f w, id⟩
theorem IsExactBaseChange₄.trans (I : AutomorphicTensorProduct.In) {K N P : Fld} [NumberField K] [NumberField N] [NumberField P] {h : K ≤ N} {h' : N ≤ P}
    (hb : ∀ v, (ov h v).card ≤ K.relfinrank N) (hb' : ∀ w, (ov h' w).card ≤ N.relfinrank P) (hp : 0 < N.relfinrank P)
    {a : CF K} {b : CF N} {c : CF P} (x : IsExactBaseChange₄ h a b) (y : IsExactBaseChange₄ h' b c) : IsExactBaseChange₄ (h.trans h') a c := by
  refine ⟨y.unit, y.rk.trans x.rk, ((I.wops K N h {a} {a} {b} {b}).2 x.wbc).2.2.2.2.2 P h' {c} y.wbc, fun w s => ?_, fun φ => ?_, fun w hs => ?_⟩
  · rw [AutomorphicTensorProduct.placeUnder_trans h h'] at s ⊢
    obtain ⟨s1, e1⟩ := x.up _ s
    obtain ⟨s2, e2⟩ := y.up w s1
    refine ⟨s2, ?_⟩
    rw [e2, e1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h h' w]
    exact Multiset.map_congr rfl fun z _ => (pow_mul z _ _).symm
  · rw [y.inf, x.inf]; rfl
  · obtain ⟨-, sp1, sp2⟩ := (fun q => And.intro q.1 q.2) (AutomorphicTensorProduct.split_down h h' hb hb' hp (und (h.trans h') w))|>.imp_right (· hs) |> fun q => (⟨q.1, q.2.1, q.2.2⟩ : _ ∧ _ ∧ _)
    have e : und h (und h' w) = und (h.trans h') w := (AutomorphicTensorProduct.placeUnder_trans h h' w).symm
    obtain ⟨f1, d1⟩ := x.dn (und h' w) (by rw [e]; exact sp1)
    obtain ⟨f2, d2⟩ := y.dn w (sp2 _ e)
    refine ⟨by rw [AutomorphicTensorProduct.fd_trans h h' w, f1, f2], fun s => ?_⟩
    rw [← e]; exact d1 (d2 s)
section step
variable {k' k'' : Fld} [NumberField k'] [NumberField k''] {d : ℕ} {s : G} {σ : k'' ≃+* k''} {η : Hecke k'}
theorem exists_cuspidal_baseChange_of_ramified_step (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (C : CycExt k' k'' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx k') {a : CF k'} (u : a.f.Unitary) {p : AutomorphicTensorProduct.Pl k'} (sp : SphI {a} p) (np : ¬ η.Unr p) : ∃ b, IsExactBaseChange₄ C.le a b := by
  obtain ⟨-, BC, Fm⟩ := AC k' k'' d s σ η C dp tc
  obtain ⟨A', uA', wA', -⟩ := BC a u
  have ua : AutomorphicTensorProduct.Unit ({a} : Isob k') := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u
  have ne : twI η {a} ≠ {a} := fun e => by
    have e1 : (cf (a.f.tw η) a.2 : CF k') = a := by
      simpa [twI] using e
    have s0 : (a.f.loc p).Sph := sp a (Multiset.mem_singleton_self a)
    have s1 : SphI {cf (a.f.tw η) a.2} p := by rw [e1]; exact sp
    exact np (SolubleTowers.S1.sph_unr I.glob a.f a.2 η s0 (s1 _ (Multiset.mem_singleton_self _)))
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 ((Fm.1 a A' ua uA' wA').1 ne)
  have rk := ((I.wops k' k'' C.le {a} {a} {b} {b}).2 wA').2.1
  have rb : b.rk = a.rk := by simpa [rank] using rk
  have W := fun w => WB k' k'' d s σ η C dp {a} {b} w ua uA' wA'
  refine ⟨b, ⟨uA' b (Multiset.mem_singleton_self b), rb, wA', fun w s => (W w).1 s, (IA k' k'' d s σ η C dp tc {a} {b} ua uA').1 wA', fun w hs => ⟨CMBaseChange.inertiaDeg_eq_one_of_splitIn C dp hs, (W w).2 (unr_of_split C dp hs)⟩⟩⟩
end step
theorem tw_le {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : K ≤ N := by
  induction t with
  | refl => exact le_rfl
  | step k' k'' d s σ η C t dp hp ih => exact ih.trans C.le
theorem exists_cuspidal_baseChange_along_tower (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) :
    ∀ [NumberField K] [NumberField N] (h : K ≤ N), CyclicBaseChange.C.TCx K → (∀ v, (ov h v).card ≤ K.relfinrank N) ∧
      ∀ a : CF K, a.f.Unitary → (∀ v, und (rationals_le K) v ∉ Z → SphI {a} v) → ∃ b, IsExactBaseChange₄ h a b ∧ ∀ w, und (rationals_le N) w ∉ Z → SphI {b} w := by
  induction t with
  | refl =>
    intro _ _ h tc
    refine ⟨fun v => ?_, fun a u sa => ⟨a, IsExactBaseChange₄.rfl' h u, sa⟩⟩
    have := AutomorphicTensorProduct.splitIn_refl v
    unfold SplitIn at this
    rw [ncard_places_above_eq_card_ov] at this
    exact this.le
  | step k' k'' d s σ η C t dp hp ih =>
    intro _ _ h tc
    have h1 := tw_le t
    obtain ⟨cd, ia⟩ := ih h1 tc
    have tc' : CyclicBaseChange.C.TCx k' := fun φ r => tc _ (r.comp (incl h1))
    have hb' := cyc_card C dp
    have hpos : 0 < k'.relfinrank k'' := by rw [relfinrank_cyc C dp]; exact dp.pos
    have hd := fun v => (AutomorphicTensorProduct.split_down h1 C.le cd hb' hpos v).1
    refine ⟨hd, fun a u sa => ?_⟩
    obtain ⟨b, cb, sb⟩ := ia a u sa
    obtain ⟨p, pz, np⟩ := hp
    obtain ⟨c, cc⟩ := exists_cuspidal_baseChange_of_ramified_step I WB AC IA C dp tc' cb.unit (sb p pz) np
    refine ⟨c, IsExactBaseChange₄.trans I cd hb' hpos cb cc, fun w hw => ?_⟩
    have e : und (rationals_le k') (und C.le w) = und (rationals_le k'') w := (AutomorphicTensorProduct.placeUnder_trans (rationals_le k') C.le w).symm
    exact (cc.up w (sb _ (by rw [e]; exact hw))).1
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
section key
variable {K K' M : Fld} [NumberField K] [NumberField K'] [NumberField M] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem satake_induction_eq_sum_twists (I : AutomorphicTensorProduct.In) (C : CycExt K K' d s σ η) (dp : d.Prime) {X : Isob K} {A₁ : Isob K'} (a : AutomorphicTensorProduct.Pl K → Multiset ℂ)
    (wX : IsWeakAutomorphicInduction C.le A₁ X) (s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0)
    (s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w)) :
    ∀ᶠ v in cofinite, satI X v = ∑ j ∈ Finset.range d, (a v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
  have W0 : IsWeakAutomorphicInduction C.le {LocalBaseChange₃.trivialCuspForm K'} (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) :=
    ((I.p1 K K' d s σ _ C dp _ _ _ _ LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm LocalBaseChange₃.unitary_trivialCuspForm).1 (LocalBaseChange₃.weakBaseChange_one₃ C.le)).2.2.2.2
  have wX' := wX
  rw [PolarisedDeformation.da.isWeakInduction_iff] at W0 wX'
  filter_upwards [wX', W0, s0, s1, ae_card I.glob X, ae_card I.glob (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}), CMBaseChange.ae_orbT I η d {LocalBaseChange₃.trivialCuspForm K}] with v e1 e0 n0 e2 c c0 a0
  have E := LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand (ov C.le v) (fd C.le) (satI (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) v) (fun _ => {1}) (a v)
    (by rw [e0]; exact Finset.prod_congr rfl fun x _ => by rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm])
  simp only [CMBaseChange.tensor_singleton_one_left] at E
  have E4 : tens (satI (twistOrbitSum η d {LocalBaseChange₃.trivialCuspForm K}) v) (a v) = ∑ j ∈ Finset.range d, (a v).map (· * (η.loc v (SymplecticTransfer.unif v) : ℂ) ^ j) := by
    rw [a0, CMBaseChange.tensor_finset_sum_left]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LocalBaseChange₃.isobaricSatake_trivialCuspForm]
    simp only [tens, Multiset.map_singleton, Multiset.singleton_bind]
    exact Multiset.map_congr rfl fun z _ => by ring
  rw [← E4]
  refine eq_of_eulerPoly_eq c.2 ?_ ?_
  · intro b hb
    obtain ⟨p, hp, hb⟩ := Multiset.mem_bind.1 hb
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hb
    exact mul_ne_zero (c0.2 p hp) (n0 q hq)
  · rw [e1, E]
    exact Finset.prod_congr rfl fun x hx => by rw [e2 x (BaseChangeAndInduction.mem_placesOver₆.1 hx)]
theorem key (I : AutomorphicTensorProduct.In) (h : K ≤ M) (C : CycExt K K' d s σ η) (dp : d.Prime) {X : Isob K} {A₁ : Isob K'} {A : Isob M}
    (a : AutomorphicTensorProduct.Pl K → Multiset ℂ) (wX : IsWeakAutomorphicInduction C.le A₁ X) (s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0)
    (s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w))
    (s2 : ∀ᶠ u in cofinite, satI A u = (a (und h u)).map (· ^ fd h u)) : WBC h X (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d A) := by
  filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := h) (satake_induction_eq_sum_twists I C dp a wX s0 s1), s2, CMBaseChange.ae_orbT I (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h η) d A,
    BaseChangeAndInduction.eventually_placeUnder (h := h) (LocalCoefficients.BaseChangeRankOne.unr_ae η)] with u e1 e2 e3 ur
  rw [e3, e1, BaseChangeAndInduction.multiset_map_finset_sum₇, e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [BaseChangeAndInduction.tw_const rfl η ur, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun z _ => by simp only [Function.comp]; ring
end key
section fam
variable {F : Fld} [NumberField F]
theorem isBaseChangeExactAbove_cast {M M' : Fld} [NumberField M] [NumberField M'] (e : M = M') {h : F ≤ M} (h' : F ≤ M') {π : CF F} {G : AutomorphicTensorProduct.Pl F → Prop}
    {A : Isob M} (i : IsBaseChangeExactAbove h π G A) : ∃ A', IsBaseChangeExactAbove h' π G A' := by
  subst e; exact ⟨A, i⟩
variable {K K' : Fld} [NumberField K] [NumberField K'] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem exists_isBaseChangeExactAbove_trans (I : AutomorphicTensorProduct.In) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (C : CycExt K K' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx K) {h : F ≤ K} {π : CF F} {Gp : AutomorphicTensorProduct.Pl F → Prop} {A : Isob K} (i : IsBaseChangeExactAbove h π Gp A) : ∃ A', IsBaseChangeExactAbove (h.trans C.le) π Gp A' := by
  obtain ⟨-, BC, -⟩ := AC K K' d s σ η C dp tc
  obtain ⟨A', r, u, e⟩ := SolubleTowers.NonUnitaryCyclicLifts.one hN C dp BC A
  obtain ⟨u1, r1, e1, i1⟩ := i
  have uA' := (u u1).1
  have W : WBC C.le A A' := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := C.le) (UnitarityOfLifts.all_sph I.glob A)] with w s using (e w s).2
  refine ⟨A', uA', r.trans r1, fun w g => ?_, fun φ => ?_⟩
  · rw [AutomorphicTensorProduct.placeUnder_trans h C.le w] at g ⊢
    obtain ⟨s1, t1⟩ := e1 _ g
    obtain ⟨s2, t2⟩ := e w s1
    refine ⟨s2, ?_⟩
    rw [t2, t1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h C.le w]
    exact Multiset.map_congr rfl fun z _ => (pow_mul z _ _).symm
  · rw [(IA K K' d s σ η C dp tc A A' u1 uA').1 W φ, i1]; rfl
theorem totallyComplex_of_le {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k') (tc : CyclicBaseChange.C.TCx k) : CyclicBaseChange.C.TCx k' :=
  fun φ r => tc _ (r.comp (incl h))
theorem nf_sup (T : SolubleTowers.TwF) (a b : Fld) [NumberField a] [NumberField b] : NumberField (a ⊔ b : Fld) := by
  obtain ⟨n, -⟩ := T.2.2.2.2.2.2 a b
  exact n
theorem fam_up (I : AutomorphicTensorProduct.In) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (C : CycExt K K' d s σ η) (dp : d.Prime)
    (tc : CyclicBaseChange.C.TCx K) {h : F ≤ K} {π : CF F} (fam : HasBaseChangeTowerFamily₂ h π) : HasBaseChangeTowerFamily₂ (h.trans C.le) π := by
  intro B Z gB
  obtain ⟨k, nk, nKk, h', A, tw, sp, iB⟩ := fam B Z gB
  have n1 : NumberField (K' ⊔ k : Fld) := nf_sup T K' k
  have n2 : NumberField ((K ⊔ k) ⊔ K' : Fld) := nf_sup T _ K'
  have e : (K ⊔ k) ⊔ K' = K' ⊔ k := by
    apply le_antisymm
    · exact sup_le (sup_le (C.le.trans le_sup_left) le_sup_right) le_sup_left
    · exact sup_le le_sup_right ((le_sup_right : k ≤ K ⊔ k).trans le_sup_left)
  have tc' : CyclicBaseChange.C.TCx (K ⊔ k : Fld) := totallyComplex_of_le le_sup_left tc
  rcases cmp K K' d s σ η C dp (K ⊔ k) ((K ⊔ k) ⊔ K') le_sup_left rfl with c | ⟨t, τ, -, D⟩
  · have e2 : (K ⊔ k : Fld) = K' ⊔ k := by rw [← e]; exact (sup_eq_left.2 c).symm
    obtain ⟨A', iA'⟩ := isBaseChangeExactAbove_cast e2 ((h.trans C.le).trans le_sup_left) iB
    exact ⟨k, nk, n1, h', A', tw, sp, iA'⟩
  · obtain ⟨A₂, i₂⟩ := exists_isBaseChangeExactAbove_trans I hN AC IA D dp tc' iB
    obtain ⟨A', iA'⟩ := isBaseChangeExactAbove_cast e ((h.trans C.le).trans le_sup_left) i₂
    exact ⟨k, nk, n1, h', A', tw, sp, iA'⟩
end fam
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
theorem eventually_isUnramifiedAtConjugates (I : AutomorphicTensorProduct.In) {F : Fld} [NumberField F] (π : CF F) : ∀ᶠ v in cofinite, IsUnramifiedAtConjugates π v := by
  have s := UnitarityOfLifts.all_sph I.glob ({π} : Isob F)
  by_cases c : IsCMField F
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) := Function.LeftInverse.injective fun v =>
      ((AutomorphicTensorProduct.splitF F F F le_rfl le_rfl).2.2.2.2.1 v).1
    have s2 := inj.tendsto_cofinite.eventually s
    filter_upwards [s, s2] with v a b
    exact ⟨a, by intro _; exact b⟩
  · exact s.mono fun v a => ⟨a, by intro i; exact absurd i c⟩
theorem wbc_map_of_forall_singleton (I : AutomorphicTensorProduct.In) {K N : Fld} [NumberField K] [NumberField N] {h : K ≤ N} {X : Isob K} {f : CF K → CF N}
    (H : ∀ a ∈ X, WBC h {a} {f a}) : WBC h X (X.map f) := by
  induction X using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun v => by simp [satI]
  | cons a X ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add]
    exact ((I.wops K N h {a} X {f a} (X.map f)).2 (H a (Multiset.mem_cons_self _ _))).1 (ih fun b m => H b (Multiset.mem_cons_of_mem m))
theorem le_twistOrbit₂ {K : Fld} [NumberField K] {d : ℕ} (hd : 0 < d) (η : Hecke K) (A : Isob K) : A ≤ twistOrbitSum η d A := by
  have e : twI (η.pow ((0 : ℕ) : ℤ)) A = A := by
    unfold twI
    conv_rhs => rw [← Multiset.map_id A]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [id]
    rw [TwistActionPoleCount.tw_pow_zero]
    rfl
  unfold twistOrbitSum
  calc A = twI (η.pow ((0 : ℕ) : ℤ)) A := e.symm
    _ ≤ _ := Finset.single_le_sum (f := fun j : ℕ => twI (η.pow (j : ℤ)) A) (fun _ _ => zero_le) (Finset.mem_range.2 hd)
theorem bind_map' {α β γ : Type} (U : Multiset α) (f : α → β) (g : β → Multiset γ) (h : α → Multiset γ)
    (H : ∀ a ∈ U, g (f a) = h a) : (U.map f).bind g = U.bind h := by
  simp only [Multiset.bind, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl H
theorem tw_pos {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : 0 < K.relfinrank N := by
  induction t with
  | refl => rw [IntermediateField.relfinrank_self]; exact one_pos
  | step k' k'' d s σ η C t dp hp ih =>
    rw [← IntermediateField.relfinrank_mul_relfinrank (tw_le t) C.le, relfinrank_cyc C dp]
    exact Nat.mul_pos ih dp.pos
theorem exists_length_of_ramifiedPrimeCyclicTower {Z : Finset (AutomorphicTensorProduct.Pl Q0)} {K N : Fld} (t : RamifiedPrimeCyclicTower Z K N) : ∃ n, SolubleTowers.PrimeCyclicTowerLe n K N := by
  induction t with
  | refl => exact ⟨0, .refl 0 _⟩
  | step k' k'' d s σ η C t dp hp ih =>
    obtain ⟨n, q⟩ := ih
    exact ⟨n + 1, .step n _ k' k'' d s σ η C q dp⟩
section desc
variable {F K K' : Fld} [NumberField F] [NumberField K] [NumberField K'] {d : ℕ} {s : G} {σ : K' ≃+* K'} {η : Hecke K}
theorem exists_baseChange_satake_eq_map_pow (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (t : TowerTranslation)
    (hK : F ≤ K) (tc : CyclicBaseChange.C.TCx K) (C : CycExt K K' d s σ η) (dp : d.Prime) {π : CF F} (fam : HasBaseChangeTowerFamily₂ hK π) {A₁ : Isob K'}
    (iA : IsBaseChangeExactAbove (hK.trans C.le) π (IsUnramifiedAtConjugates π) A₁) {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) (wX : IsWeakAutomorphicInduction C.le A₁ X) (Z : Finset (AutomorphicTensorProduct.Pl Q0))
    (z1 : ∀ p ∉ Z, UnrIn (rationals_le K) p) (z2 : ∀ p ∉ Z, UnrIn (rationals_le K') p) (z3 : ∀ v, und (rationals_le K) v ∉ Z → SphI X v)
    (B : Finset (AutomorphicTensorProduct.Pl F)) (gB : ∀ v ∈ B, IsUnramifiedAtConjugates π v) : ∃ U, U ≤ X ∧ AutomorphicTensorProduct.Unit U ∧ rank U = 2 ∧ (∀ φ, isobaricInfinitesimalCharacter U φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl hK))) ∧
      ∀ w, und hK w ∈ B → SphI U w ∧ satI U w = (satI {π} (und hK w)).map (· ^ fd hK w) := by
  obtain ⟨k, nk, nKk, h', A, tw, sp, iB⟩ := fam B Z gB
  obtain ⟨h'', nn, tK, -, sK, dK⟩ := t F k K hK Z z1 tw
  have hKM : K ≤ K ⊔ k := le_sup_left
  obtain ⟨cd, ia⟩ := exists_cuspidal_baseChange_along_tower I WB AC IA tK hKM tc
  have n2 : NumberField ((K ⊔ k) ⊔ K' : Fld) := nf_sup T _ K'
  have n3 : NumberField (K' ⊔ k : Fld) := nf_sup T K' k
  have ne : ¬ K' ≤ K ⊔ k := fun c => by
    have e : K' ⊔ k = K ⊔ k := le_antisymm (sup_le c le_sup_right) (sup_le_sup_right C.le k)
    have d1 := dK K' C.le z2
    rw [e] at d1
    have m := IntermediateField.relfinrank_mul_relfinrank C.le c
    rw [d1, relfinrank_cyc C dp] at m
    have pos := tw_pos tK
    have := dp.two_le
    nlinarith
  rcases cmp K K' d s σ η C dp (K ⊔ k) ((K ⊔ k) ⊔ K') hKM rfl with c | ⟨t', τ, -, D⟩
  · exact absurd c ne
  let a : AutomorphicTensorProduct.Pl K → Multiset ℂ := fun v => (satI {π} (und hK v)).map (· ^ fd hK v)
  have s0 : ∀ᶠ v in cofinite, ∀ z ∈ a v, z ≠ 0 := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK) (ae_card I.glob ({π} : Isob F))] with v c z hz
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hz
    exact pow_ne_zero _ (c.2 b hb)
  have s1 : ∀ᶠ v in cofinite, ∀ w, und C.le w = v → satI A₁ w = (a v).map (· ^ fd C.le w) := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK) (eventually_isUnramifiedAtConjugates I π)] with v g w e
    have e' : und (hK.trans C.le) w = und hK v := by rw [AutomorphicTensorProduct.placeUnder_trans hK C.le w, e]
    have q := (iA.2.2.1 w (by rw [e']; exact g)).2
    rw [q, e', AutomorphicTensorProduct.fd_trans hK C.le w, e]
    simp only [a, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pow_mul z _ _
  have s2 : ∀ᶠ u in cofinite, satI A u = (a (und hKM u)).map (· ^ fd hKM u) := by
    filter_upwards [BaseChangeAndInduction.eventually_placeUnder (h := hK.trans hKM) (UnitarityOfLifts.all_sph I.glob ({π} : Isob F))] with u g
    have q := (iB.2.2.1 u g).2
    rw [q]
    have e1 : und (hK.trans le_sup_left : F ≤ K ⊔ k) u = und hK (und hKM u) := AutomorphicTensorProduct.placeUnder_trans hK hKM u
    have e2 : fd (hK.trans le_sup_left : F ≤ K ⊔ k) u = fd hK (und hKM u) * fd hKM u := AutomorphicTensorProduct.fd_trans hK hKM u
    rw [e1, e2]
    simp only [a, Multiset.map_map]
    exact Multiset.map_congr rfl fun z _ => pow_mul z _ _
  have wkey := key I hKM C dp a wX s0 s1 s2
  have ex : ∀ a : CF K, a ∈ X → ∃ b, IsExactBaseChange₄ hKM a b := fun a ma => by
    obtain ⟨b, c, -⟩ := ia a (uX a ma) (fun v hv x hx => by rw [Multiset.mem_singleton.1 hx]; exact z3 v hv a ma)
    exact ⟨b, c⟩
  have ne' : Nonempty (CF (K ⊔ k : Fld)) := ⟨LocalBaseChange₃.trivialCuspForm _⟩
  choose! f hf using ex
  have wM : WBC hKM X (X.map f) := wbc_map_of_forall_singleton I fun a m => (hf a m).wbc
  have uM : AutomorphicTensorProduct.Unit (X.map f) := fun b hb => by
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
    exact (hf a m).unit
  have uO : AutomorphicTensorProduct.Unit (twistOrbitSum (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm hKM η) d A) := LocalBaseChange₃.unitary_twistOrbit₂ I.glob (BaseChangeAndInduction.isUnitaryHeckeCharacter_of_cyclic_prime D dp) d iB.1
  have eM := CMBaseChange.weakBaseChange_unique₂ I uM uO wM wkey
  obtain ⟨U, hU, eU⟩ := le_of_map f X A (by rw [eM]; exact le_twistOrbit₂ dp.pos _ _)
  subst eU
  have hU' : ∀ a ∈ U, IsExactBaseChange₄ hKM a (f a) := fun a m => hf a (Multiset.mem_of_le hU m)
  have hr : rank U = 2 := by
    have e : rank (U.map f) = rank U := by
      unfold rank
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun a m => (hU' a m).rk
    rw [← e]; exact iB.2.1
  have hz : U ≠ 0 := fun h0 => by simp [h0, rank] at hr
  obtain ⟨a0, m0⟩ := Multiset.exists_mem_of_ne_zero hz
  refine ⟨U, hU, fun x hx => uX x (Multiset.mem_of_le hU hx), hr, fun φ => ?_, fun w m => ?_⟩
  · obtain ⟨ψ, rfl⟩ := InductionSelfDuality.exists_ext hKM φ
    have e : isobaricInfinitesimalCharacter (U.map f) ψ = isobaricInfinitesimalCharacter U (ψ.comp (incl hKM)) := by
      unfold isobaricInfinitesimalCharacter
      refine bind_map' _ _ _ _ fun a m => ?_
      simpa [isobaricInfinitesimalCharacter] using (hU' a m).inf ψ
    rw [← e, iB.2.2.2 ψ]
    rfl
  · obtain ⟨x, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ hKM w
    have e1 : und (hK.trans le_sup_left : F ≤ K ⊔ k) x = und hK (und hKM x) := AutomorphicTensorProduct.placeUnder_trans hK hKM x
    have e2 : fd (hK.trans le_sup_left : F ≤ K ⊔ k) x = fd hK (und hKM x) * fd hKM x := AutomorphicTensorProduct.fd_trans hK hKM x
    have hs : SplitIn hKM (und hKM x) := sK _ (sp _ m)
    obtain ⟨sA, eA⟩ := iB.2.2.1 x (by rw [e1]; exact (gB _ m).1)
    have mA : ∀ a ∈ U, SphI {f a} x := fun a ma y hy => by
      rw [Multiset.mem_singleton.1 hy]
      exact sA _ (Multiset.mem_map_of_mem f ma)
    have f1 : fd hKM x = 1 := ((hU' a0 m0).dn x hs).1
    have sU : SphI U (und hKM x) := fun a ma => ((hU' a ma).dn x hs).2 (mA a ma) a (Multiset.mem_singleton_self a)
    have e3 : satI (U.map f) x = satI U (und hKM x) := by
      unfold satI
      refine bind_map' _ _ _ _ fun a ma => ?_
      have := ((hU' a ma).up x (fun y hy => by rw [Multiset.mem_singleton.1 hy]; exact sU a ma)).2
      simpa [satI, f1] using this
    refine ⟨sU, ?_⟩
    rw [← e3, eA, e1, e2, f1, mul_one]
theorem desc (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (t : TowerTranslation)
    (hK : F ≤ K) (tc : CyclicBaseChange.C.TCx K) (C : CycExt K K' d s σ η) (dp : d.Prime) {π : CF F} (fam : HasBaseChangeTowerFamily₂ hK π) {A₁ : Isob K'}
    (iA : IsBaseChangeExactAbove (hK.trans C.le) π (IsUnramifiedAtConjugates π) A₁) : ∃ A, IsBaseChangeExactAbove hK π (IsUnramifiedAtConjugates π) A := by
  obtain ⟨AI, -, -⟩ := AC K K' d s σ η C dp tc
  obtain ⟨X, uX, wX, -⟩ := SolubleTowers.InductionAlongTowers.hasAutomorphicInduction_of_unitary C.le AI A₁ iA.1
  have f1 := Filter.eventually_cofinite.1 (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae (rationals_le K))
  have f2 := Filter.eventually_cofinite.1 (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae (rationals_le K'))
  have f3 : {v : AutomorphicTensorProduct.Pl K | ¬ SphI X v}.Finite := Filter.eventually_cofinite.1 (UnitarityOfLifts.all_sph I.glob X)
  let Z : Finset (AutomorphicTensorProduct.Pl Q0) := f1.toFinset ∪ f2.toFinset ∪ (f3.image (und (rationals_le K))).toFinset
  have z1 : ∀ p ∉ Z, UnrIn (rationals_le K) p := fun p hp => by
    by_contra n
    exact hp (Finset.mem_union_left _ (Finset.mem_union_left _ (f1.mem_toFinset.2 n)))
  have z2 : ∀ p ∉ Z, UnrIn (rationals_le K') p := fun p hp => by
    by_contra n
    exact hp (Finset.mem_union_left _ (Finset.mem_union_right _ (f2.mem_toFinset.2 n)))
  have z3 : ∀ v, und (rationals_le K) v ∉ Z → SphI X v := fun v hv => by
    by_contra n
    exact hv (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 ⟨v, n, rfl⟩))
  by_contra hne
  let good : Isob K → Prop := fun U => U ≤ X ∧ AutomorphicTensorProduct.Unit U ∧ rank U = 2 ∧ ∀ φ, isobaricInfinitesimalCharacter U φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl hK))
  have bad : ∀ U, good U → ∃ w, IsUnramifiedAtConjugates π (und hK w) ∧ ¬ (SphI U w ∧ satI U w = (satI {π} (und hK w)).map (· ^ fd hK w)) := by
    rintro U ⟨a, b, c, e⟩
    by_contra hh
    refine hne ⟨U, b, c, fun w g => ?_, e⟩
    by_contra q
    exact hh ⟨w, g, q⟩
  let B : Finset (AutomorphicTensorProduct.Pl F) := (Multiset.powerset X).toFinset.biUnion fun U =>
    if hU : good U then {und hK (bad U hU).choose} else ∅
  have gB : ∀ v ∈ B, IsUnramifiedAtConjugates π v := fun v hv => by
    obtain ⟨U, -, m⟩ := Finset.mem_biUnion.1 hv
    by_cases hU : good U
    · rw [dif_pos hU, Finset.mem_singleton] at m
      rw [m]; exact (bad U hU).choose_spec.1
    · rw [dif_neg hU] at m; simp at m
  obtain ⟨U, a, b, c, e, f⟩ := exists_baseChange_satake_eq_map_pow I WB AC IA cmp T t hK tc C dp fam iA uX wX Z z1 z2 z3 B gB
  have hU : good U := ⟨a, b, c, e⟩
  refine (bad U hU).choose_spec.2 (f _ ?_)
  refine Finset.mem_biUnion.2 ⟨U, Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 a), ?_⟩
  rw [dif_pos hU]
  exact Finset.mem_singleton_self _
end desc
theorem tower (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (tr : TowerTranslation)
    {n : ℕ} {F k : Fld} (t : SolubleTowers.PrimeCyclicTowerLe n F k) : ∀ [NumberField F] (L : Fld) [NumberField L] (h : F ≤ L) (π : CF F), CyclicBaseChange.C.TCx L → HasBaseChangeTowerFamily₂ h π →
      ∀ (M : Fld) [NumberField M] (hM : F ≤ M), M = L ⊔ k → HasBaseChangeTowerFamily₂ hM π ∧ ((∃ A, IsBaseChangeExactAbove hM π (IsUnramifiedAtConjugates π) A) → ∃ A, IsBaseChangeExactAbove h π (IsUnramifiedAtConjugates π) A) := by
  induction t with
  | refl n k =>
    intro _ L _ h π tc fam M _ hM e
    have e' : M = L := e.trans (sup_eq_left.2 h)
    subst e'
    exact ⟨fam, id⟩
  | step n k k' k'' d s σ η C t dp ih =>
    intro _ L _ h π tc fam M _ hM e
    have hkk := (T.1 n k k' t).1
    have n0 : NumberField (L ⊔ k' : Fld) := nf_sup T L k'
    have hM0 : k ≤ L ⊔ k' := hkk.trans le_sup_right
    obtain ⟨fam0, down⟩ := ih L h π tc fam (L ⊔ k') hM0 rfl
    have tc0 : CyclicBaseChange.C.TCx (L ⊔ k' : Fld) := totallyComplex_of_le le_sup_left tc
    have eM : M = (L ⊔ k') ⊔ k'' := by rw [e, sup_assoc, sup_eq_right.2 C.le]
    rcases cmp k' k'' d s σ η C dp (L ⊔ k') M le_sup_right eM with c | ⟨t', τ, -, D⟩
    · have e' : M = L ⊔ k' := eM.trans (sup_eq_left.2 c)
      subst e'
      exact ⟨fam0, down⟩
    · exact ⟨fam_up I hN AC IA cmp T D dp tc0 fam0, fun ⟨A₁, iA⟩ => down (desc I WB AC IA cmp T tr hM0 tc0 D dp fam0 iA)⟩
theorem patch_of (I : AutomorphicTensorProduct.In) (WB : SolubleTowers.WXb) (hN : SolubleTowers.NonUnitaryIsobaricCyclicTransfer) (AC : CyclicBaseChange.C.ArthurClozel₂ CyclicBaseChange.C.TCx) (IA : CyclicBaseChange.C.InfCharCompatibility CyclicBaseChange.C.TCx) (cmp : SolubleTowers.Cmp) (T : SolubleTowers.TwF) (tr : TowerTranslation) : TotallyComplexPatching₂ := by
  intro F L _ _ h π _ r u tL fam
  have tc : CyclicBaseChange.C.TCx L := fun φ => InfinitePlace.isComplex_mk_iff.1 (tL.isComplex (InfinitePlace.mk φ))
  obtain ⟨k₁, n1, n2, h', A₁, tw, -, iA⟩ := fam ∅ ∅ (by simp)
  obtain ⟨n, tn⟩ := exists_length_of_ramifiedPrimeCyclicTower tw
  obtain ⟨-, down⟩ := tower I WB hN AC IA cmp T tr tn L h π tc fam (L ⊔ k₁) (h.trans le_sup_left) rfl
  exact down ⟨A₁, iA.1, iA.2.1, fun w g => iA.2.2.1 w g.1, iA.2.2.2⟩
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k M : Fld} [NumberField k] [NumberField M]
theorem satake_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (w : AutomorphicTensorProduct.Pl M) (s : (χ.cusp.loc (und h w)).Sph) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w).Sph ∧
      sat ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w) = (sat (χ.cusp.loc (und h w))).map (· ^ fd h w) := by
  have G := BaseChangeAndInduction.Main.glob
  obtain ⟨-, Z, hZ, hp⟩ := (G k 1 χ.cusp (und h w) one_pos).2.2.2.2.2.2.2.2.2.1 s
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke] at hp
  obtain ⟨z, rfl, e⟩ := Multiset.map_eq_singleton.1 hp.symm
  have e1 : lch χ (und h w) = nu _ z := (BaseChangeAndInduction.charClass_injective e).symm
  have e2 : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = nu _ z := by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, e1]; exact BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow rfl z
  obtain ⟨a, b⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G _ w e2
  refine ⟨a, b.trans ?_⟩
  rw [hZ]
  simp only [Multiset.map_singleton]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w]
theorem infinityType_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (φ : M →+* ℂ) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.inf φ = χ.cusp.inf (φ.comp (incl h)) := by
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param]
  let _ := (incl h).toAlgebra
  exact congrArg _ (Hecke.hecke_norm_embeddingParam LocalCoefficients.locInf χ φ)
theorem key_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (w : AutomorphicTensorProduct.Pl M) (s : (a.f.loc (und h w)).Sph) :
    ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w).Sph ∧
      sat ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := by
  subst e; exact satake_heckeCharCompNorm h χ w s
theorem inf_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (φ : M →+* ℂ) :
    (cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.inf φ = a.f.inf (φ.comp (incl h)) := by
  subst e; exact infinityType_heckeCharCompNorm h χ φ
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
theorem GL2BaseChangeComposition.characterBaseChange_holds : CharacterBaseChange₂ := fun k M _ _ h A uA r1 => by
  have ex : ∀ a : CF k, ∃ χ : Hecke k, a ∈ A → a = cf χ.cusp one_pos := fun a => by
    by_cases m : a ∈ A
    · obtain ⟨⟨n, f⟩, hn⟩ := a
      obtain rfl : n = 1 := r1 _ m
      obtain ⟨χ, rfl⟩ := exists_hecke f
      exact ⟨χ, fun _ => rfl⟩
    · exact ⟨Hecke.one k, fun c => absurd c m⟩
  choose c hc using ex
  let g : CF k → CF M := fun a => cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (c a)).cusp one_pos
  refine ⟨A.map g, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
    have u : (c a).cusp.Unitary := by
      have := uA a m
      rw [hc a m] at this; exact this
    exact LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u
  · unfold rank
    rw [Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a m => (r1 a m).symm)
  · intro w s
    have key : ∀ a ∈ A, ((g a).f.loc w).Sph ∧ sat ((g a).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := fun a m =>
      key_of h a (c a) (hc a m) w (s a m)
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
      exact (key a m).1
    · unfold satI
      rw [Multiset.bind_map, Multiset.map_bind]
      exact Multiset.bind_congr fun a m => (key a m).2
  · intro φ
    unfold isobaricInfinitesimalCharacter
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun a m => inf_of h a (c a) (hc a m) φ
end CyclicBaseChange.E
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem ramifiedPrimeCyclicTower_mono {Z Z' : Finset (AutomorphicTensorProduct.Pl Q0)} (s : Z ⊆ Z') {k K : Fld} (t : RamifiedPrimeCyclicTower Z' k K) : RamifiedPrimeCyclicTower Z k K := by
  induction t with
  | refl => exact .refl _
  | step k' k'' d s' σ η C t hd hr ih =>
    obtain ⟨p, a, b⟩ := hr
    exact .step _ k' k'' d s' σ η C ih hd ⟨p, fun m => a (s m), b⟩
theorem exZ (L : Fld) [NumberField L] (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ Z' : Finset (AutomorphicTensorProduct.Pl Q0), Z ⊆ Z' ∧ ∀ p ∉ Z', UnrIn (rationals_le L) p := by
  have f : {p : AutomorphicTensorProduct.Pl Q0 | ¬ UnrIn (rationals_le L) p}.Finite := Filter.eventually_cofinite.1 (CMBaseChange.eventually_unramifiedIn (rationals_le L))
  refine ⟨Z ∪ f.toFinset, Finset.subset_union_left, fun p hp => ?_⟩
  by_contra c
  exact hp (Finset.mem_union_right _ (f.mem_toFinset.2 c))
theorem isBaseChangeExactAbove_sup {F L k : Fld} [NumberField F] [NumberField L] [NumberField k] [NumberField (L ⊔ k : Fld)]
    (h : F ≤ L) (h' : F ≤ k) {π : CF F} {A : Isob k} (hA : IsBaseChangeExactAbove h' π (SphI {π}) A) {A' : Isob (L ⊔ k : Fld)}
    (u : AutomorphicTensorProduct.Unit A') (r : rank A' = 2) (G : AutomorphicTensorProduct.Pl k → Prop) (hG : ∀ v, SphI {π} (und h' v) → G v)
    (e : ∀ w : AutomorphicTensorProduct.Pl (L ⊔ k : Fld), G (und le_sup_right w) → SphI A (und le_sup_right w) →
      SphI A' w ∧ satI A' w = (satI A (und le_sup_right w)).map (· ^ fd le_sup_right w))
    (ei : ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl (le_sup_right : k ≤ L ⊔ k)))) :
    IsBaseChangeExactAbove (h.trans le_sup_left) π (SphI {π}) A' := by
  refine ⟨u, r, fun w s => ?_, fun φ => ?_⟩
  · have e1 : und (h.trans le_sup_left : F ≤ L ⊔ k) w = und h' (und (le_sup_right : k ≤ L ⊔ k) w) :=
      BaseChangeAndInduction.placeUnder_trans₂ h' le_sup_right w
    have e2 : fd (h.trans le_sup_left : F ≤ L ⊔ k) w = fd h' (und (le_sup_right : k ≤ L ⊔ k) w) * fd (le_sup_right : k ≤ L ⊔ k) w :=
      BaseChangeAndInduction.fd_trans h' le_sup_right w
    rw [e1] at s
    obtain ⟨a, b⟩ := hA.2.2.1 _ s
    obtain ⟨c, d⟩ := e w (hG _ s) a
    refine ⟨c, d.trans ?_⟩
    rw [b, Multiset.map_map, e1, e2]
    exact Multiset.map_congr rfl fun x _ => (pow_mul _ _ _).symm
  · rw [ei, hA.2.2.2]; rfl
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := by
  intro F L _ _ h π tr rk un B Z hB
  obtain ⟨N, _, R, gN, hR, H⟩ := d F L h π tr rk un
  obtain ⟨Z', sZ, uZ⟩ := exZ L Z
  obtain ⟨k, _, _, h', bk, tw, sp, via, dec⟩ := f F N R B Z' tr gN fun v hv =>
    ⟨fun m => (hR v).1 m (hB v hv).1, fun m => (hR _).1 m ((hB v hv).2)⟩
  obtain ⟨h'', _, twL, ⟨n, tn⟩, -, -⟩ := t F k L h Z' uZ tw
  refine ⟨k, inferInstance, inferInstance, h', ?_⟩
  obtain ⟨A, iA, hA⟩ := H k h' n bk tn via dec
  have uA := iA.1
  rcases hA with ⟨D, rfl, hS⟩ | r1
  · obtain ⟨A', u', r', e', i'⟩ := c k bk D (L ⊔ k) le_sup_right (fun v hv => (hS v hv).2)
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' r' (· ∉ D.Sig)
      (fun v s m => (hR _).1 (hS v m).1 s) (fun w g _ => e' w g) i'⟩
  · obtain ⟨A', u', r', e', i'⟩ := characterBaseChange_holds k (L ⊔ k) le_sup_right A uA r1
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' (r'.trans iA.2.1) (fun _ => True) (fun _ _ => trivial)
      (fun w _ s => e' w s) i'⟩
end CyclicBaseChange.E
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem unr_iff {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) (v : AutomorphicTensorProduct.Pl k) : η.Unr v ↔ AutomorphicTensorProduct.UnrIn C.le v := by
  rw [(AutomorphicTensorProduct.places k k' d s σ η C hd v).2.2.2.1, ClassFieldsTheory.H.cond_zero (Hecke.loc_cont η v)]
  refine ⟨fun h => BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_of_hecke h), fun h x hx => ?_⟩
  exact h x (F.mem_completionUnits_iff_ord.2 (LocalCoefficients.Loc.od_eq_of_norm_eq₂ (x := ptV k v) (k := 0) (by rw [neg_zero, zpow_zero]; exact hx)))

theorem ex_pt (v : AutomorphicTensorProduct.Pl k) : ∃ P hP, (PolarisedDeformation.pt k P hP).v = v :=
  ⟨(ptV k v).P, (ptV k v).max, HeightOneSpectrum.ext (ptV k v).ov⟩

theorem under_place_of_prime_eq (h : k ≤ k') (P hP) : und h (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl

theorem not_unramified_heckeCharCompNorm (h : k ≤ k') (χ : Hecke k) (P hP) (H : Ine P ⊓ Gal k ≤ Gal k') (r : ¬ χ.Unr (PolarisedDeformation.pt k P hP).v) :
    ¬ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).Unr (PolarisedDeformation.pt k' P hP).v := fun c => r fun u hu => by
  obtain ⟨w, rfl⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (PolarisedDeformation.pt k P hP) u
  have o : F.od (weilReciprocityMap (PolarisedDeformation.pt k P hP) w) = 0 := LocalCoefficients.Loc.od_eq_of_norm_eq₂ (k := 0) (by rw [neg_zero, zpow_zero]; exact hu)
  rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, neg_eq_zero] at o
  have m := (WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k P hP) w w.2).1.1 o
  have m' : (w : G) ∈ LocalInertiaGroup k' P := ⟨m.1, H m⟩
  have mw := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt k' P hP)).1 m'
  have o' := (WeilDeligneTheory.weil.ker (PolarisedDeformation.pt k' P hP) w mw).1.2 m'
  have l := LocalCoefficients.BaseChangeRankOne.lePt h P hP
  have n1 : LocalCoefficients.BaseChangeRankOne.nmP (AutomorphicRepresentationsGL.ptk k P hP) (AutomorphicRepresentationsGL.ptk k' P hP) h (weilReciprocityMap _ ⟨w, mw⟩) = weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) w :=
    Units.ext ((LocalCoefficients.BaseChangeRankOne.nmP_coe_eq_norm l _).trans (LocalCoefficients.wlf.rc.norm _ _ l w ⟨w, mw⟩ rfl).symm)
  have := c (weilReciprocityMap (PolarisedDeformation.pt k' P hP) ⟨w, mw⟩) (by
    refine (LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := PolarisedDeformation.pt k' P hP) _).trans ?_
    rw [LocalCoefficients.Loc.od_recL_eq_neg_deg, neg_neg]
    exact (congrArg _ o').trans (zpow_zero _))
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_loc h χ P hP, MonoidHom.comp_apply] at this
  exact (congrArg _ n1.symm).trans this
end

theorem twN {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : ∃ n, SolubleTowers.PrimeCyclicTowerLe n F k := by
  induction t with
  | refl => exact ⟨0, .refl _ _⟩
  | step k' k'' d s σ η C t hd r ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .step n _ _ _ d s σ η C h hd⟩

theorem le_of_ramifiedPrimeCyclicTower {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : F ≤ k := by
  obtain ⟨n, h⟩ := twN t
  exact (SolubleTowers.twF.1 n F k h).1

theorem ramifiedPrimeCyclicTower_trans {Z F k k'} (t : RamifiedPrimeCyclicTower Z F k) (t' : RamifiedPrimeCyclicTower Z k k') : RamifiedPrimeCyclicTower Z F k' := by
  induction t' with
  | refl => exact t
  | step k' k'' d s σ η C _ hd r ih => exact .step _ _ _ d s σ η C ih hd r

end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
theorem ex_aux (k : Fld) [NumberField k] [IsCMField k] {d : ℕ} (hd : d.Prime) (S : Finset (AutomorphicTensorProduct.Pl k)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ (p : AutomorphicTensorProduct.Pl k) (η : Chr (ptV k p)), Split p ∧ p ∉ S ∧ und (rationals_le k) p ∉ Z ∧ Continuous η ∧ η ^ d = 1 ∧
      ∃ u : (ptV k p).Kˣ, ‖(u : (ptV k p).K)‖ = 1 ∧ η u ≠ 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  have fc := fd_cyc hd.pos
  obtain ⟨B, hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B S (m := 1) one_ne_zero
  obtain ⟨B', hC, -, hC'⟩ := WeilDeligneTheory.B.exists_B Z (m := 1) one_ne_zero
  obtain ⟨Q, hQ, o, sp, -⟩ := exists_t (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := Q0) (N := k ⊔ cyc d) bot_le (B ∪ B' ∪ d.primeFactors)
    (fun p hp => by
      simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | h
      exacts [hB p h, hC p h, Nat.prime_of_mem_primeFactors h]) 0
  have sp' : ∀ g ∈ Dec Q, g ∈ Gal k ∧ g ∈ Gal (cyc d) := fun g hg => mem_Gal_sup.1 (sp ⟨hg, SolubleTowers.ImaginaryQuadraticFields.gal_q0 g⟩)
  have dv := SolubleTowers.FrobeniusMatching.norm_mod (K := k) hQ d hd.pos (fun p hp => o p (by simp [Finset.mem_union, hp, -Nat.mem_primeFactors]))
    fun g hg => (sp' g hg.1).2
  obtain ⟨χ, -, hχ⟩ := PolarisedDeformation.b1b.ex_chi (ptV k (PolarisedDeformation.pt k Q hQ).v) dv
  obtain ⟨u, u0, u1⟩ := hχ (Multiplicative.ofAdd 1)
  refine ⟨(PolarisedDeformation.pt k Q hQ).v, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d).comp χ, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff k Q).2 fun g hg => (sp' g hg.1).1,
    (hB' Q fun p hp => o p (by simp [hp])).1, ?_, ?_, ?_, u, ?_, fun e => ?_⟩
  · rw [under_place_of_prime_eq]; exact (hC' Q fun p hp => o p (by simp [hp])).1
  · refine continuous_of_continuousAt_one _ (continuousAt_const.congr (f := fun _ => 1) ?_)
    filter_upwards [WeilDeligneTheory.pow_nhds (PolarisedDeformation.pt k Q hQ).v hd.ne_zero] with a ⟨y, e⟩
    show 1 = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)
    rw [e, map_pow, WeilDeligneTheory.pow_r, map_one]
  · ext a
    show ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)) ^ d : ℂˣ).1 = 1
    rw [← map_pow, WeilDeligneTheory.pow_r, map_one]; rfl
  · rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, u0, neg_zero, zpow_zero]
  · have e' : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ u) = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d 1 := e.trans (map_one _).symm
    have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective d e'
    rw [u1] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm))

theorem step0 {F N k : Fld} [NumberField N] [NumberField k] [IsCMField k] (g : GalOver F N) (hk : F ≤ k) (hU : IsUnramifiedCMField k)
    (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (T U : Finset (AutomorphicTensorProduct.Pl k)) (hT : ∀ v ∈ T, Split v ∧ AutomorphicTensorProduct.cv v ∉ T ∧ v ∉ U ∧ AutomorphicTensorProduct.cv v ∉ U)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' d s σ ξ), Ok C.le ∧
      (∃ p, und (rationals_le k) p ∉ Z ∧ ¬ ξ.Unr p) ∧ (∀ v ∈ U, SplitIn C.le v) ∧
      ∀ Q hQ, (PolarisedDeformation.pt k Q hQ).v ∈ T → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q := by
  have cvv : ∀ v : AutomorphicTensorProduct.Pl k, AutomorphicTensorProduct.cv (AutomorphicTensorProduct.cv v) = v := fun v => by
    have h := (AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2
    exact (h.1 v).1
  obtain ⟨p, τ, ps, pS, pZ, τc, τd, u, un, τu⟩ := ex_aux k hd (T ∪ U ∪ (T ∪ U).image AutomorphicTensorProduct.cv) Z
  have p1 : p ∉ T ∪ U := fun h => pS (Finset.mem_union_left _ h)
  have p2 : AutomorphicTensorProduct.cv p ∉ T ∪ U := fun h => pS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, cvv p⟩))
  have hex : ∀ v : AutomorphicTensorProduct.Pl k, ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ (η ≠ 1 → v ∈ T ∨ v = p) ∧
      (v = p → ∃ u : (ptV k v).Kˣ, ‖(u : (ptV k v).K)‖ = 1 ∧ η u ≠ 1) ∧ (v ∈ T →
      ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ), ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal →
        Q.under (𝓞 k) = v.asIdeal → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q) := fun v => by
    by_cases e : v = p
    · subst e
      exact ⟨τ, τc, τd, fun _ => .inr rfl, fun _ => ⟨u, un, τu⟩, fun h => (p1 (Finset.mem_union_left _ h)).elim⟩
    by_cases hv : v ∈ T ∧ ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 k) = v.asIdeal ∧ relDecompGroup N k Q = H₀
    · obtain ⟨m, Q, hQ, ho, e'⟩ := hv
      obtain ⟨η, a, b, c'⟩ := CMBaseChange.not_le_relDecompGroup_of_eq g hk hd φ hφ hg v Q hQ ho e'
      exact ⟨η, a, b, fun _ => .inl m, fun h => (e h).elim, fun _ => c'⟩
    · exact ⟨1, continuous_const, MonoidHom.ext fun a => by simp, fun h => (h rfl).elim, fun h => (e h).elim,
        fun m _ _ _ _ _ _ _ Q hQ ho e' => (hv ⟨m, Q, hQ, ho, e'⟩).elim⟩
  choose η h1 h2 h3 h4 h5 using hex
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, hOk, -, hloc⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds k d k (insert p (T ∪ U)) η hU hd inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ fun v _ => ⟨h1 v, h2 v, fun n => by
      rcases h3 v n with m | rfl
      · obtain ⟨a, b, -, c⟩ := hT v m
        refine ⟨a, fun h => ?_⟩
        rcases Finset.mem_insert.1 h with e | h
        · exact p2 (by rw [← e, cvv]; exact Finset.mem_union_left _ m)
        · exact (Finset.mem_union.1 h).elim b c
      · exact ⟨ps, fun h => (Finset.mem_insert.1 h).elim ps p2⟩⟩
  refine ⟨k', i₁, i₂, s, σ, ξ, C, hOk, ⟨p, pZ, fun c => ?_⟩, fun v hv => ?_, fun Q hQ m => ?_⟩
  · obtain ⟨u, a, b⟩ := h4 p rfl
    exact b (by rw [← hloc p (Finset.mem_insert_self _ _)]; exact c u a)
  · refine ((AutomorphicTensorProduct.places k k' d s σ ξ C hd v).2.1).2 ((hloc v (by simp [hv])).trans ?_)
    by_contra n
    rcases h3 v n with m | rfl
    · exact (hT v m).2.2.1 hv
    · exact p1 (Finset.mem_union_right _ hv)
  · exact h5 _ m k' s σ ξ C (hloc _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))) Q hQ rfl
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
structure TowerBaseChangeData₂ {F : Fld} [NumberField F] (R B : Finset (AutomorphicTensorProduct.Pl F)) where
  k : Fld
  [nf : NumberField k]
  [cm : IsCMField k]
  h : F ≤ k
  unr : IsUnramifiedCMField k
  sp : ∀ w, und h w ∈ R → Split w
  spl : ∀ v ∈ B, SplitIn h v
attribute [instance] TowerBaseChangeData₂.nf TowerBaseChangeData₂.cm
variable {F N : Fld} [NumberField F] [NumberField N] {R B : Finset (AutomorphicTensorProduct.Pl F)} (Z : Finset (AutomorphicTensorProduct.Pl Q0))
def Rel (a b : TowerBaseChangeData₂ R B) : Prop := Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl F))) a.k b.k ∧ RamifiedPrimeCyclicTower Z a.k b.k
variable {Z}
theorem Rel.trans {a b c : TowerBaseChangeData₂ R B} (h : Rel Z a b) (h' : Rel Z b c) : Rel Z a c :=
  ⟨(AutomorphicTensorProduct.towerF _ _ _ h.1).2.1 _ h'.1, ramifiedPrimeCyclicTower_trans h.2 h'.2⟩
theorem Rel.le {a b : TowerBaseChangeData₂ R B} (h : Rel Z a b) : a.k ≤ b.k := le_of_ramifiedPrimeCyclicTower h.2

theorem mem_ovr_iff_und_mem {k : Fld} [NumberField k] (h : F ≤ k) (P hP) : P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)) ↔ und h (PolarisedDeformation.pt k P hP).v ∈ R := by
  rw [under_place_of_prime_eq]
  refine ⟨fun ⟨_, v, hv, e⟩ => ?_, fun m => ⟨hP, _, m, rfl⟩⟩
  rwa [show (PolarisedDeformation.pt F P hP).v = v from HeightOneSpectrum.ext e]

variable (Z)
theorem step1 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    (T : Finset (AutomorphicTensorProduct.Pl a.k)) (hT : ∀ v ∈ T, und a.h v ∈ R ∧ AutomorphicTensorProduct.cv v ∉ T)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ b, Rel Z a b ∧ ∀ Q hQ, (PolarisedDeformation.pt a.k Q hQ).v ∈ T → relDecompGroup N a.k Q = H₀ → ¬ H₀ ≤ relDecompGroup N b.k Q := by
  have mU : ∀ w, w ∈ B.biUnion (ov a.h) ↔ und a.h w ∈ B := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, ok, r, sU, key⟩ := step0 g a.h a.unr Z T (B.biUnion (ov a.h)) (fun v hv => by
    obtain ⟨m, c⟩ := hT v hv
    refine ⟨a.sp v m, c, fun h => (hB _ ((mU v).1 h)).1 m, fun h => ?_⟩
    rw [mU] at h
    rcases tc with t | t
    · rw [SolubleTowers.Tc.placeBelow_conjPlace₂ a.h t] at h
      exact (hB _ h).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace] at h
      have := (hB _ h).2
      have e := (AutomorphicTensorProduct.splitF F F F le_rfl le_rfl).2.2.2.2
      rw [(e.1 _).1] at this
      exact this m) hd φ hφ hg
  have sf := AutomorphicTensorProduct.splitF F a.k k' a.h C.le
  refine ⟨⟨k', a.h.trans C.le, ok.1, fun w hw => ?_, fun v hv => ?_⟩, ⟨.step _ _ _ d s σ ξ C (.refl _) hd ok.1 fun v => ?_,
    .step _ _ _ d s σ ξ C (.refl _) hd r⟩, key⟩
  · rw [(sf.1 w).1] at hw
    have e := (AutomorphicTensorProduct.splitF a.k k' k' C.le le_rfl).2.2.2.2
    exact e.2.2 w (a.sp _ hw)
  · exact (sf.2.1 v).2.2 (a.spl v hv) fun w hw => sU w ((mU w).2 (hw ▸ hv))
  · by_cases c : Split v
    · exact .inl c
    refine .inr (.inr ⟨(ok.2 v).resolve_left c, Set.disjoint_left.2 fun P ⟨hP, w, hw, e⟩ m => c (a.sp v ?_)⟩)
    obtain rfl : w = v := hw
    have := (mem_ovr_iff_und_mem a.h P hP).1 m
    rwa [show (PolarisedDeformation.pt a.k P hP).v = w from HeightOneSpectrum.ext e] at this

theorem step2 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    {P₀ : Ideal Zb} (h₀ : P₀.IsMaximal) (ne : relDecompGroup N a.k P₀ ≠ Gal N)
    (mx : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), relDecompGroup N a.k P₀ ≤ relDecompGroup N a.k P → relDecompGroup N a.k P = relDecompGroup N a.k P₀) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), ¬ relDecompGroup N a.k P₀ ≤ relDecompGroup N b.k P := by
  obtain ⟨d, hd, φ, hφ, hg⟩ := CMBaseChange.exists_prime_order_character_relDecompGroup g a.h P₀ h₀ ne
  have mS : ∀ w, w ∈ R.biUnion (ov a.h) ↔ und a.h w ∈ R := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  have e := (AutomorphicTensorProduct.splitF a.k a.k a.k le_rfl le_rfl).2.2.2.2
  obtain ⟨T, t1, t2, t3⟩ := CMBaseChange.exists_half_of_involution AutomorphicTensorProduct.cv (fun v => (e.1 v).1) (R.biUnion (ov a.h)) fun v hv => a.sp v ((mS v).1 hv)
  obtain ⟨b, ab, kb⟩ := step1 Z g tc hB a T (fun v hv => ⟨(mS v).1 (t1 hv), t2 v hv⟩) hd φ hφ hg
  have mT : ∀ w, w ∈ (R.biUnion (ov a.h) \ T).biUnion (ov ab.le) ↔ und ab.le w ∈ R.biUnion (ov a.h) ∧ und ab.le w ∉ T :=
    fun w => by rw [← Finset.mem_sdiff]; simp only [Finset.mem_biUnion (t := ov ab.le), BaseChangeAndInduction.mem_placesOver₆, exists_eq_right']
  obtain ⟨c, bc, kc⟩ := step1 Z g tc hB b ((R.biUnion (ov a.h) \ T).biUnion (ov ab.le)) (fun w hw => by
    obtain ⟨m, n⟩ := (mT w).1 hw
    refine ⟨?_, fun h => ((mT _).1 h).2 ?_⟩
    · rw [show und b.h w = und a.h (und ab.le w) from BaseChangeAndInduction.placeUnder_trans₂ a.h ab.le w]; exact (mS _).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace]; exact (t3 _ m).resolve_left n) hd φ hφ hg
  refine ⟨c, ab.trans bc, fun P hP l => ?_⟩
  have l1 := l.trans (CMBaseChange.relDecompGroup_anti N bc.le P)
  have l2 := CMBaseChange.relDecompGroup_anti N ab.le P
  have e0 := mx P hP (l1.trans l2)
  by_cases m : (PolarisedDeformation.pt a.k P hP.1).v ∈ T
  · exact kb P hP.1 m e0 l1
  · refine kc P hP.1 ((mT _).2 ?_) (le_antisymm (l2.trans e0.le) l1) l
    rw [under_place_of_prime_eq]
    exact ⟨(mS _).2 ((mem_ovr_iff_und_mem a.h P hP.1).1 hP), m⟩

theorem ind (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal b.k ≤ Gal N := by
  induction hm : {H : Subgroup G | Gal N ≤ H ∧ ∃ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), H ≤ relDecompGroup N a.k P}.ncard
    using Nat.strong_induction_on generalizing a with | _ m ih => ?_
  by_cases hall : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal a.k ≤ Gal N
  · exact ⟨a, ⟨.refl _, .refl _⟩, hall⟩
  push Not at hall
  obtain ⟨P₁, h₁, hne⟩ := hall
  obtain ⟨P₀, h₀, ne, mx⟩ := CMBaseChange.exists_maximal_relDecompGroup h₁ hne
  obtain ⟨b, ab, key⟩ := step2 Z g tc hB a h₀.1 ne mx
  have : (Gal N).FiniteIndex := gal_fi inferInstance
  obtain ⟨c, bc, h⟩ := ih _ (hm ▸ Set.ncard_lt_ncard ⟨fun H ⟨h1, P, hP, h2⟩ => ⟨h1, P, hP, h2.trans (CMBaseChange.relDecompGroup_anti N ab.le P)⟩,
    fun hsub => by
      obtain ⟨-, P, hP, h⟩ := hsub ⟨CMBaseChange.gal_le_relDecompGroup N a.k P₀, P₀, h₀, le_rfl⟩
      exact key P hP h⟩ ((CMBaseChange.finite_subgroups_ge_of_finiteIndex (Gal N)).subset fun H h => h.1)) b rfl
  exact ⟨c, ab.trans bc, h⟩

theorem fld : PrescribedDecompositionFields := by
  intro F N _ _ R B Z tc g hB
  obtain ⟨Q, sp, -, -, p₁, n₁, p₂, n₂, r₁, -, u₂, r₂⟩ := TotallyRealFunctoriality.v4 F (R ∪ B ∪ Z.biUnion (ov (rationals_le F))) tc
  have nz : ∀ p ∉ R ∪ B ∪ Z.biUnion (ov (rationals_le F)), und (rationals_le F) p ∉ Z := fun p h m =>
    h (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩))
  have sR : Q.Spl R := fun v hv => sp v (by simp [hv])
  have t0 : RamifiedPrimeCyclicTower Z F Q.k := by
    obtain ⟨P, hP, rfl⟩ := ex_pt p₂
    haveI := hP
    refine .step _ _ _ 2 _ _ _ Q.C₂ (.step _ _ _ 2 _ _ _ Q.C₁ (.refl _) Nat.prime_two ⟨p₁, nz _ n₁, r₁⟩) Nat.prime_two
      ⟨(PolarisedDeformation.pt Q.E P hP).v, ?_, not_unramified_heckeCharCompNorm _ _ P hP (BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn Q.C₁.le ((unr_iff Q.C₁ Nat.prime_two _).1 u₂) rfl) r₂⟩
    have := nz _ n₂
    rwa [under_place_of_prime_eq] at this ⊢
  let a : TowerBaseChangeData₂ R B := ⟨Q.k, Q.le, Q.base.1, fun w hw => (sR _ hw).2.2 w rfl, fun v hv =>
    ((AutomorphicTensorProduct.splitF F Q.E Q.k Q.C₁.le Q.C₂.le).2.1 v).2.2 (sp v (by simp [hv])).1 (sp v (by simp [hv])).2.1⟩
  obtain ⟨b, ab, h⟩ := ind Z g tc hB a
  exact ⟨b.k, b.nf, b.cm, b.h, (AutomorphicTensorProduct.towerF _ _ _ ab.1).2.2.2.2 Q.base, ramifiedPrimeCyclicTower_trans t0 ab.2, b.spl, ⟨Q, sR, ab.1⟩,
    fun P hP m => h P ⟨hP, _, m, rfl⟩⟩
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
namespace CyclicBaseChange.E
theorem fld : PrescribedDecompositionFields := PrescribedDecompositionChoice.fld
end CyclicBaseChange.E
end
section
open NumberField
namespace CyclicBaseChange.E
theorem patch (t : TowerTranslation) : TotallyComplexPatching₂ :=
  TowerPatching.patch_of SolubleTowers.M.I (SolubleTowers.wXb SolubleTowers.M.I) SolubleTowers.M.nonUnitaryLifts_holds CyclicBaseChange.C.arthurClozel_totallyComplex
    (CyclicBaseChange.C.infCharCompatibility_of_arthurClozel CyclicBaseChange.C.SolubleTransferFields.upC SolubleTowers.M.I SolubleTowers.M.infO (CyclicBaseChange.C.converseCyclicSteps_totallyComplex CyclicBaseChange.C.centralCharacter_aux_statement) SolubleTowers.M.qe SolubleTowers.cmp SolubleTowers.twF) SolubleTowers.cmp SolubleTowers.twF t
end CyclicBaseChange.E
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem card_over {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (τ : k →+* ℂ) :
    (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (incl h) = τ).card = k.relfinrank K := by
  letI : Algebra k K := (incl h).toAlgebra
  letI : Algebra k ℂ := τ.toAlgebra
  haveI : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  rw [(CharactersWithLocalConditions.relfinrank_eq h).1, ← BaseChangeAndInduction.Q.finrank_eq h]
  rw [← AlgHom.card k K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }
variable {k K : Fld} [NumberField k] [NumberField K]
end CyclicBaseChange.E.GL2BaseChangeComposition
end
end
section
namespace CyclicBaseChange.E
theorem chr : CharacterBaseChange₂ := GL2BaseChangeComposition.characterBaseChange_holds
theorem fam (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy f t d c
end CyclicBaseChange.E
end
