import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanDatum
import Functoriality.SmallRank.AutomorphicForms.TensorProducts.SegmentLemmas
import Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.MaassForms
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Functoriality.SmallRank.AutomorphicForms.Temperedness.UnramifiedTower
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.FiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.TensorLocalData
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open CMBaseChange (isobaricSegments cgM sg)
section loc
variable {x : Pt}
theorem below (S : Multiset ℝ) (c : ℝ) (h : ∀ a ∈ S, a < c) : ∃ θ < c, ∀ a ∈ S, a ≤ θ := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨c - 1, by linarith, by simp⟩
  | cons a S ih =>
    obtain ⟨θ, l, b⟩ := ih fun y m => h y (Multiset.mem_cons_of_mem m)
    refine ⟨max a θ, max_lt (h a (Multiset.mem_cons_self _ _)) l, fun y m => ?_⟩
    rcases Multiset.mem_cons.1 m with rfl | m
    · exact le_max_left _ _
    · exact (b y m).trans (le_max_right _ _)
theorem top_of {N M : Multiset (Cl x × ℕ)} (h : CentresDominated N M) {p : Cl x × ℕ} (m : p ∈ N) (d : 0 < dm p.1) :
    ∃ r ∈ M, nx p.1 ≤ nx r.1 := by
  by_contra c
  push Not at c
  obtain ⟨θ, l, b⟩ := below (M.map fun r => nx r.1) (nx p.1) (by
    intro a ma
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ma
    exact c r hr)
  have z : hg θ M = 0 := by
    refine Multiset.sum_eq_zero fun a ma => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ma
    have := b _ (Multiset.mem_map_of_mem (fun r : Cl x × ℕ => nx r.1) hr)
    rw [max_eq_right (by linarith), mul_zero]
  have nn : ∀ a ∈ N.map (fun p : Cl x × ℕ => (dm p.1 * (p.2 + 1) : ℝ) * max (nx p.1 - θ) 0), 0 ≤ a := fun a ma => by
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 ma
    positivity
  have g := Multiset.single_le_sum nn _ (Multiset.mem_map_of_mem _ m)
  have pos : 0 < (dm p.1 * (p.2 + 1) : ℝ) * max (nx p.1 - θ) 0 := by
    have d' : (0 : ℝ) < dm p.1 := by exact_mod_cast d
    have : 0 < max (nx p.1 - θ) 0 := lt_max_of_lt_left (by linarith)
    positivity
  have := h θ
  rw [z] at this
  have e : hg θ N = (N.map (fun p : Cl x × ℕ => (dm p.1 * (p.2 + 1) : ℝ) * max (nx p.1 - θ) 0)).sum := rfl
  linarith
end loc
variable {k : Fld} [NumberField k]
theorem u1 {x : CF k} (h : x.f.Unitary) : AutomorphicTensorProduct.Unit ({x} : Isob k) := fun π e => by
  rw [Multiset.mem_singleton.1 e]
  exact h
theorem segments_singleton (σ : CF k) (v : AutomorphicTensorProduct.Pl k) : isobaricSegments {σ} v = sg (localComponentClass σ.f v) := by simp [isobaricSegments, isobaricLocalClasses]
theorem principalSeries_support_singleton_of_mem {σ : CF k} {v : AutomorphicTensorProduct.Pl k} {B : Isob k} (m : σ ∈ B) (h : PS (isobaricSupport B v)) : PS (isobaricSupport {σ} v) := fun c mc => by
  refine h c (Multiset.mem_bind.2 ⟨σ, m, ?_⟩)
  simpa [isobaricSupport] using mc
theorem clv_eq_tw_clv_unitary (I : In) (σ : CF k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass σ.f v = tw (nu _ (yy σ : ℂ)) (localComponentClass (U σ).f v) := by
  have e := ((I.glob k σ.rk (uu σ) v σ.2).2.2.2.2.2.2.1 (yy σ : ℂ))
  rw [← f_eq σ] at e
  exact e
theorem seg_U (I : In) (σ : CF k) (v : AutomorphicTensorProduct.Pl k) {r : Cl (ptV k v) × ℕ} (m : r ∈ isobaricSegments {σ} v) :
    ∃ r' ∈ isobaricSegments {U σ} v, nx r.1 = nx r'.1 + yy σ := by
  have h1 := CMBaseChange.isUnlinkedSegmentProduct_sg_clv I σ v
  have h2 := (CMBaseChange.isUnlinkedSegmentProduct_sg_clv I (U σ) v).tw (dim_localComponentClass_pos I (U σ) v) (nu_cont (yy σ : ℂ))
  rw [← clv_eq_tw_clv_unitary I σ v] at h2
  have e := h2.uniq h1
  rw [segments_singleton, e] at m
  obtain ⟨r', hr', rfl⟩ := Multiset.mem_map.1 m
  refine ⟨r', by rw [segments_singleton]; exact hr', ?_⟩
  have c := CMBaseChange.cuspidalMultisegment_isobaricSegments I {U σ} v r' (by rw [segments_singleton]; exact hr')
  have := BaseChangeAndInduction.Cv.exponent_twist_nu c (yy σ : ℂ)
  simpa using this
theorem principalSeries_support_unitary (I : In) (σ : CF k) (v : AutomorphicTensorProduct.Pl k) (h : PS (isobaricSupport {σ} v)) : PS (isobaricSupport {U σ} v) := fun c m => by
  have m' : c ∈ supp (localComponentClass (U σ).f v) := by simpa [isobaricSupport] using m
  have : tw (nu _ (yy σ : ℂ)) c ∈ isobaricSupport {σ} v := by
    have : tw (nu _ (yy σ : ℂ)) c ∈ supp (localComponentClass σ.f v) := by
      rw [clv_eq_tw_clv_unitary I σ v, supp_tw (nu_cont _) (dim_localComponentClass_pos I (U σ) v)]
      exact Multiset.mem_map_of_mem _ m'
    simpa [isobaricSupport] using this
  have := h _ this
  rwa [rank_class_twist (nu_cont _)] at this
theorem nx_lt_half_of_mem_segI (I : In) {u : CF k} (hu : u.f.Unitary) {v : AutomorphicTensorProduct.Pl k} {q : Cl (ptV k v) × ℕ} (m : q ∈ isobaricSegments {u} v) :
    nx q.1 < 1 / 2 := by
  obtain ⟨c, t, e, l⟩ := CMBaseChange.sm_segI_of_unitary I (u1 hu) v q m
  rw [Ex.nx c.pos e]
  exact (abs_lt.1 l).2
theorem principalSeries_support_of_tensor (I : In) {X Z B : Isob k} {v : AutomorphicTensorProduct.Pl k} (hX : PS (isobaricSupport X v)) (hZ : PS (isobaricSupport Z v))
    (h : isobaricSupport B v = (isobaricSupport X v).bind fun c => (isobaricSupport Z v).map (tw (cc c))) : PS (isobaricSupport B v) := fun c m => by
  rw [h] at m
  obtain ⟨a, ma, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
  rw [rank_class_twist (cc_cont (cuspidal_of_mem_isobaric_support I ma).pos)]
  exact hZ b mb
theorem step (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (td : NonunitaryTensorAtSplitPrincipalSeries) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) (π u : CF k)
    (v : AutomorphicTensorProduct.Pl k) (δ : ℝ) (uπ : π.f.Unitary) (uU : u.f.Unitary) (pπ : IsSplitPrincipalSeriesAt {π} v) (pu : IsSplitPrincipalSeriesAt {u} v) (d0 : 0 ≤ δ)
    (bd : ExponentBoundAE {π} δ) {p q : Cl (ptV k v) × ℕ} (mp : p ∈ isobaricSegments {π} v) (mq : q ∈ isobaricSegments {u} v) :
    ∃ σ : CF k, (U σ).f.Unitary ∧ IsSplitPrincipalSeriesAt {U σ} v ∧ |yy σ| ≤ δ ∧ ∃ r ∈ isobaricSegments {U σ} v, nx p.1 + nx q.1 ≤ nx r.1 + yy σ := by
  obtain ⟨B, -, s2, s3⟩ := t k {π} {u} b (u1 uπ) (u1 uU)
  have W : IsWeakTensorProduct₂ {π} {u} B := by
    have ev := (Function.Involutive.injective (AutomorphicTensorProduct.conjPlace_conjPlace₂ (k := k))).tendsto_cofinite.eventually
      (sph_ev I (({π} : Isob k) + {u}))
    filter_upwards [ev, sph_ev I {π}, sph_ev I {u}] with w a b d
    exact (s2 w a b d).2
  have sp2 : ∀ w, SphI {π} w → SphI {u} w → SphI ({π, u} : Isob k) w := fun w a c ρ m => by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
    rcases m with rfl | rfl
    · exact a _ (Multiset.mem_singleton_self _)
    · exact c _ (Multiset.mem_singleton_self _)
  have P2 : IsSplitPrincipalSeriesAt {π, u} v := by
    refine ⟨fun w => ?_, CMBaseChange.principalSeries_support_pair pπ.2.1 pu.2.1, CMBaseChange.principalSeries_support_pair pπ.2.2 pu.2.2⟩
    rcases pπ.1 w with s | s
    · exact .inl s
    rcases pu.1 w with s' | s'
    · exact .inl s'
    exact .inr (sp2 w s s')
  have maj := td k b π u B v uπ uU W P2
  have dp := CMBaseChange.isobaricSegments_dim_eq_one I pπ.2.1 p mp
  have dq := CMBaseChange.isobaricSegments_dim_eq_one I pu.2.1 q mq
  have mem : (tw (cc p.1) q.1, p.2 + q.2 - 2 * 0) ∈ cgM (isobaricSegments {π} v) (isobaricSegments {u} v) :=
    CMBaseChange.mem_cgM.2 ⟨p, mp, q, mq, 0, Nat.zero_le _, rfl⟩
  obtain ⟨r, mr, hr⟩ := top_of maj mem (by
    show 0 < dm (tw (cc p.1) q.1)
    rw [rank_class_twist (cc_cont (by rw [dp]; exact one_pos)), dq]
    exact one_pos)
  have e0 : nx (tw (cc p.1) q.1) = nx p.1 + nx q.1 := CMBaseChange.nx_tw_eq_add dp dq
  have hr' : nx p.1 + nx q.1 ≤ nx r.1 := e0 ▸ hr
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 mr
  obtain ⟨σ, hσ, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨r', mr', er⟩ := seg_U I σ v (by rw [segments_singleton]; exact m)
  refine ⟨σ, unitaryNormalisation_unitary σ, ⟨fun w => ?_, ?_, ?_⟩, h k {π} {u} B δ (u1 uπ) (u1 uU) W d0 bd σ hσ, r', mr', by linarith⟩
  · by_cases sp : Split w
    · exact .inl sp
    have cw : cv w = w := not_not.1 sp
    have sX : SphI {π} w := (pπ.1 w).resolve_left sp
    have sZ : SphI {u} w := (pu.1 w).resolve_left sp
    have sA : SphI (({π} : Isob k) + {u}) (cv w) := by
      rw [cw]
      intro ρ m
      rcases Multiset.mem_add.1 m with m | m
      · exact sX ρ m
      · exact sZ ρ m
    have s := (s2 w sA sX sZ).1 σ hσ
    refine .inr fun ρ m => ?_
    rw [Multiset.mem_singleton.1 m]
    exact AutomorphicTensorProduct.Sl.sph_abs (xu σ : ℂ) s
  · exact principalSeries_support_unitary I σ v (principalSeries_support_singleton_of_mem hσ (principalSeries_support_of_tensor I pπ.2.1 pu.2.1 (s3 v pπ.2.1 pu.2.1)))
  · exact principalSeries_support_unitary I σ (cv v) (principalSeries_support_singleton_of_mem hσ (principalSeries_support_of_tensor I pπ.2.2 pu.2.2 (s3 (cv v) pπ.2.2 pu.2.2)))
theorem reach (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (td : NonunitaryTensorAtSplitPrincipalSeries) {k : Fld} [NumberField k] [IsCMField k] (b : Base k) (π : CF k)
    (v : AutomorphicTensorProduct.Pl k) (δ : ℝ) (uπ : π.f.Unitary) (pπ : IsSplitPrincipalSeriesAt {π} v) (d0 : 0 ≤ δ) (bd : ExponentBoundAE {π} δ)
    {p : Cl (ptV k v) × ℕ} (mp : p ∈ isobaricSegments {π} v) (j : ℕ) :
    ∃ (u : CF k) (y : ℝ), u.f.Unitary ∧ IsSplitPrincipalSeriesAt {u} v ∧ y ≤ j * δ ∧ ∃ q ∈ isobaricSegments {u} v, (j + 1) * nx p.1 ≤ nx q.1 + y := by
  induction j with
  | zero => exact ⟨π, 0, uπ, pπ, by simp, p, mp, by simp⟩
  | succ j ih =>
    obtain ⟨u, y, uU, pu, hy, q, mq, hq⟩ := ih
    obtain ⟨σ, uσ, pσ, hσ, r, mr, hr⟩ := step I t h td b π u v δ uπ uU pπ pu d0 bd mp mq
    have l := (abs_le.1 hσ).2
    refine ⟨U σ, y + yy σ, uσ, pσ, ?_, r, mr, ?_⟩
    · push_cast
      linarith
    · push_cast
      linarith
theorem splitPlaceExponentBound_of_dominance (I : In) (t : AutomorphicTensorProduct.T1) (h : Sh) (td : NonunitaryTensorAtSplitPrincipalSeries) : SplitPlaceExponentBound₂ := by
  intro k _ _ b π v δ uπ pπ d0 bd p mp
  by_contra c
  push Not at c
  have hp : 0 < nx p.1 - δ := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((1 / 2 - nx p.1) / (nx p.1 - δ))
  rw [div_lt_iff₀ hp] at hj
  obtain ⟨u, y, uU, -, hy, q, mq, hq⟩ := reach I t h td b π v δ uπ pπ d0 bd mp j
  have := nx_lt_half_of_mem_segI I uU mq
  linarith
end CyclicBaseChange.FiniteExponentBound
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.FiniteExponentBound
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U xu unitaryNormalisation_unitary f_eq)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open CMBaseChange (isobaricSegments cgM sg)
theorem bd_up {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {π : CF F} {A' : Isob K} {δ : ℝ} (W : WBC h {π} A')
    (b : ExponentBoundAE {π} δ) {σ : CF K} (m : σ ∈ A') : ExponentBoundAE {σ} δ := by
  filter_upwards [W, BaseChangeAndInduction.eventually_placeUnder (h := h) b] with w a c α mα
  have m' : α ∈ satI A' w := Multiset.mem_bind.2 ⟨σ, m, by simpa [satI] using mα⟩
  rw [a] at m'
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m'
  have q0 : 0 ≤ SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl F) := (SymplecticTransfer.residueCard_pos₃ _).le
  rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, norm_pow, ← Real.rpow_natCast (SymplecticTransfer.qv (und h w : AutomorphicTensorProduct.Pl F)), ← Real.rpow_mul q0, mul_comm,
    Real.rpow_mul q0, Real.rpow_natCast]
  exact pow_le_pow_left₀ (norm_nonneg _) (c β hβ) _
theorem d_nonneg (I : In) {k : Fld} [NumberField k] {π : CF k} {δ : ℝ} (u : π.f.Unitary) (b : ExponentBoundAE {π} δ) : 0 ≤ δ := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, c, s⟩ := (b.and (sph_ev I {π})).exists
  have hv : (π.f.loc v).Sph := s _ (Multiset.mem_singleton_self _)
  obtain ⟨a, ma, l⟩ := CMBaseChange.big I π.f π.2 u hv
  have := c a (by simpa [satI] using ma)
  by_contra n
  push Not at n
  have := Real.rpow_lt_one_of_one_lt_of_neg (BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v) n
  linarith
theorem ps_mem {k : Fld} [NumberField k] [IsCMField k] {A : Isob k} {σ : CF k} {w : AutomorphicTensorProduct.Pl k} (m : σ ∈ A) (h : IsSplitPrincipalSeriesAt A w) :
    IsSplitPrincipalSeriesAt {σ} w := by
  refine ⟨fun u => ?_, principalSeries_support_singleton_of_mem m h.2.1, principalSeries_support_singleton_of_mem m h.2.2⟩
  refine (h.1 u).imp id fun s ρ e => ?_
  rw [Multiset.mem_singleton.1 e]
  exact s σ m
theorem finitePlaceExponentLeOfAE_of_reduction (I : In) (r : PrincipalSeriesReduction) (u : UpX) (x : ExponentDictionary) (tb : SplitPlaceExponentBound₂) : FinitePlaceExponentLeOfAE := by
  intro k _ tr π v δ uπ bd e he
  obtain ⟨K, _, _, hFK, A', w, bK, uA, -, W, rfl, ps⟩ := r k tr π v uπ
  obtain ⟨-, h2⟩ := u k K hFK tr (.inr inferInstance) π A' w uπ uA W
  obtain ⟨σ, hσ, hc⟩ := h2 e he
  obtain ⟨p, mp, rfl⟩ := ((x K σ w (uA σ hσ)).2.1 e).1 hc
  exact tb K bK σ w δ (uA σ hσ) (ps_mem hσ ps) (d_nonneg I uπ bd) (bd_up hFK W bd hσ) p mp
theorem satake_singleton_eq_local₂ {k : Fld} [NumberField k] (π : CF k) (v : AutomorphicTensorProduct.Pl k) : satI ({π} : Isob k) v = sat (π.f.loc v) := by simp [satI]
theorem two_mul_exF_int_of_tempered {k : Fld} [NumberField k] (π : UC k) (v : AutomorphicTensorProduct.Pl k) (h : SymmetricPowerDeduction.Loc.IsTemperedParameter₂ ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v)) :
    ∀ e ∈ exF v (ofUnitaryCusp π), ∃ m : ℤ, 2 * e = m := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 he
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 hb
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
  have z : a.2 = 0 := h a ha
  refine ⟨((locOf (ptV k v)).len a.1 : ℤ) - 1 - 2 * (j : ℤ), ?_⟩
  show 2 * (a.2 + ((((locOf (ptV k v)).len a.1 : ℝ) - 1) / 2 - (j : ℝ))) = _
  rw [z]
  push_cast
  ring
theorem y_cases {y : ℝ} (hy : |y| < 1 / 2) {M : ℤ} (e : 4 * y = M) : y = 0 ∨ y = 1 / 4 ∨ y = -1 / 4 := by
  obtain ⟨a, b⟩ := abs_lt.1 hy
  have h1 : (M : ℝ) < 2 := by linarith
  have h2 : (-2 : ℝ) < M := by linarith
  have h3 : M < 2 := by exact_mod_cast h1
  have h4 : -2 < M := by exact_mod_cast h2
  have : M = 0 ∨ M = 1 ∨ M = -1 := by omega
  rcases this with rfl | rfl | rfl
  · left
    simpa using e
  · right; left
    push_cast at e
    linarith
  · right; right
    push_cast at e
    linarith
end CyclicBaseChange.FiniteExponentBound
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
theorem CyclicBaseChange.splitPlaceExponentBound_holds (I : AutomorphicTensorProduct.In) (t : AutomorphicTensorProduct.T1) (h : CyclicBaseChange.Sh) (td : CyclicBaseChange.NonunitaryTensorAtSplitPrincipalSeries) : CyclicBaseChange.SplitPlaceExponentBound₂ := CyclicBaseChange.FiniteExponentBound.splitPlaceExponentBound_of_dominance I t h td
theorem CyclicBaseChange.finitePlaceExponentLeOfAE_holds (I : AutomorphicTensorProduct.In) (r : CyclicBaseChange.PrincipalSeriesReduction) (u : CyclicBaseChange.UpX) (x : CyclicBaseChange.ExponentDictionary) (tb : CyclicBaseChange.SplitPlaceExponentBound₂) : CyclicBaseChange.FinitePlaceExponentLeOfAE := CyclicBaseChange.FiniteExponentBound.finitePlaceExponentLeOfAE_of_reduction I r u x tb
end
end
