import ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.RightInvariance
import ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Symmetry
import Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

section carrier
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem q_gt (v : RamanujanSelberg.Pl k) : (1 : ℝ) < RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q; exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v

def ps (t : Fin r → ℂ) : ℕ → ℂ := fun m => ∑ i, t i ^ m

def Ann (v : RamanujanSelberg.Pl k) (r : ℕ) : Set (Fin r → ℂ) :=
  {t | ∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}

def SpectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) : Set (Dat k) := {x | (∀ v ∈ Sg, x v = 0) ∧ ∀ v ∉ Sg, ∃ t : Fin r → ℂ,
  (∀ i, RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖t i‖ ∧ ‖t i‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)) ∧ ∀ m, x v m = ∑ i, t i ^ m}

def LocalSpectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (r : ℕ) (v : RamanujanSelberg.Pl k) : Set (ℕ → ℂ) :=
  if v ∈ Sg then {0} else ps '' Ann v r

theorem ann_ne {v : RamanujanSelberg.Pl k} {t : Fin r → ℂ} (h : t ∈ Ann v r) (i : Fin r) : t i ≠ 0 := by
  have h1 : 0 < RamanujanSelberg.q v ^ (-(r : ℝ)) := Real.rpow_pos_of_pos (one_pos.trans (q_gt v)) _
  exact norm_pos_iff.1 (h1.trans_le (h i).1)

theorem ann_compact (v : RamanujanSelberg.Pl k) : IsCompact (Ann v r) := by
  have : Ann v r = Set.pi Set.univ (fun _ => {z : ℂ | RamanujanSelberg.q v ^ (-(r : ℝ)) ≤ ‖z‖ ∧ ‖z‖ ≤ RamanujanSelberg.q v ^ (r : ℝ)}) := by
    ext t; simp [Ann]
  rw [this]
  refine isCompact_univ_pi fun _ => (isCompact_closedBall (0 : ℂ) (RamanujanSelberg.q v ^ (r : ℝ))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun z hz => by simpa using hz.2

theorem ps_cont : Continuous (ps (r := r)) :=
  continuous_pi fun m => continuous_finsetSum _ fun i _ => (continuous_apply i).pow m

theorem spectralCarrier_eq_pi (Sg : Finset (RamanujanSelberg.Pl k)) : SpectralCarrier Sg r = Set.pi Set.univ (LocalSpectralCarrier Sg r) := by
  ext x
  simp only [SpectralCarrier, LocalSpectralCarrier, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ Sg
    · rw [if_pos hv]; exact h1 v hv
    · rw [if_neg hv]
      obtain ⟨t, ht, e⟩ := h2 v hv
      exact ⟨t, ht, funext fun m => (e m).symm⟩
  · intro h
    refine ⟨fun v hv => by simpa [hv] using h v, fun v hv => ?_⟩
    have := h v
    rw [if_neg hv] at this
    obtain ⟨t, ht, e⟩ := this
    exact ⟨t, ht, fun m => (congrFun e m).symm⟩

theorem isCompact_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) : IsCompact (SpectralCarrier Sg r) := by
  rw [spectralCarrier_eq_pi]
  refine isCompact_univ_pi fun v => ?_
  unfold LocalSpectralCarrier
  split_ifs
  · exact isCompact_singleton
  · exact (ann_compact v).image ps_cont

theorem perm_of_map {t s : Fin r → ℂ} (h : Finset.univ.val.map t = Finset.univ.val.map s) :
    ∃ σ : Equiv.Perm (Fin r), s = t ∘ σ := by
  have hc : ∀ z, Fintype.card {i // s i = z} = Fintype.card {i // t i = z} := fun z => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have := congrArg (Multiset.count z) h
    rw [Multiset.count_map, Multiset.count_map] at this
    have e : ∀ u : Fin r → ℂ, (Finset.univ.filter fun x => u x = z).card =
        (Multiset.filter (fun a => z = u a) Finset.univ.val).card := fun u => by
      rw [Finset.card_def, Finset.filter_val]; congr 1; exact Multiset.filter_congr fun x _ => eq_comm
    rw [e, e]; exact this.symm
  let e : ∀ z, {i // s i = z} ≃ {i // t i = z} := fun z => Fintype.equivOfCardEq (hc z)
  exact ⟨Equiv.ofFiberEquiv e, funext fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem esymm_of_ps {t s : Fin r → ℂ} (h : ps t = ps s) :
    ∀ j, (Finset.univ.val.map t).esymm j = (Finset.univ.val.map s).esymm j := by
  have key : ∀ (u : Fin r → ℂ) (j : ℕ), (j : ℂ) * (Finset.univ.val.map u).esymm j = (-1) ^ (j + 1) *
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map u).esymm a.1 * ps u a.2 := by
    intro u j
    have := congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℂ j)
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, MvPolynomial.aeval_esymm_eq_multiset_esymm,
      MvPolynomial.psum, MvPolynomial.aeval_X] at this
    unfold ps
    exact this
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Multiset.esymm]
    have e1 := key t j
    have e2 := key s j
    have e3 : ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map t).esymm a.1 * ps t a.2 =
        ∑ a ∈ Finset.HasAntidiagonal.antidiagonal j with a.1 < j, (-1) ^ a.1 * (Finset.univ.val.map s).esymm a.1 * ps s a.2 := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [ih a.1 (Finset.mem_filter.1 ha).2, h]
    rw [e3, ← e2] at e1
    exact mul_left_cancel₀ (by exact_mod_cast hj.ne') e1

theorem map_of_ps {t s : Fin r → ℂ} (h : ps t = ps s) : Finset.univ.val.map t = Finset.univ.val.map s :=
  RamanujanSelberg.HeckeCosetSatake.vieta (by simp) fun i _ => esymm_of_ps h i

end carrier

section lam
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Sph
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem exists_finset_heckeEigenvalue_eq_sum (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ∃ S : Finset (GL (Fin r) (v.adicCompletion k) ⧸ RamanujanSelberg.KO v r), ∀ t : Fin r → ℂ,
      sphericalHeckeEigenvalue₂ v t g = ∑ c ∈ S, dl v (1 / 2) (iwasawaExponents v c.out) * ∏ i, t i ^ iwasawaExponents v c.out i := by
  obtain ⟨S, hSo, -⟩ := exists_finset_hecke_eq_sum (k := k) v g
  exact ⟨S, fun t => by unfold sphericalHeckeEigenvalue₂; rw [← hSo, finsum_mem_coe_finset]⟩

theorem continuousOn_heckeEigenvalue (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ContinuousOn (fun t : Fin r → ℂ => sphericalHeckeEigenvalue₂ v t g) {t | ∀ i, t i ≠ 0} := by
  obtain ⟨S, hS⟩ := exists_finset_heckeEigenvalue_eq_sum v g
  simp_rw [hS]
  refine continuousOn_finsetSum _ fun c _ => continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
  exact (continuous_apply i).continuousOn.zpow₀ _ fun t ht => Or.inl (ht i)

def Fv' (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) (y : ℕ → ℂ) : ℂ :=
  if h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, y m = ∑ i, t i ^ m then sphericalHeckeEigenvalue₂ v h.choose g else 0

theorem evalDatum_eq_localEigenvalue (x : Dat k) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) : evX x v g = Fv' v g (x v) := rfl

theorem localEigenvalue_powerSum_eq_heckeEigenvalue (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) :
    Fv' v g (ps t) = sphericalHeckeEigenvalue₂ v t g := by
  have hex : ∃ t' : Fin r → ℂ, (∀ i, t' i ≠ 0) ∧ ∀ m, ps t m = ∑ i, t' i ^ m := ⟨t, ht, fun m => rfl⟩
  unfold Fv'
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  have e : ps hex.choose = ps t := funext fun m => (h2 m).symm
  obtain ⟨σ, hσ⟩ := perm_of_map (map_of_ps e)
  exact (ArtinGaloisProofs.a12_satake.lamG_comp_perm v h1 σ g).symm.trans (congrArg (fun u => sphericalHeckeEigenvalue₂ v u g) hσ.symm)

theorem evalDatum_eq_heckeEigenvalue {x : Dat k} {v : RamanujanSelberg.Pl k} {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) (hx : ∀ m, x v m = ∑ i, t i ^ m)
    (g : GL (Fin r) (v.adicCompletion k)) : evX x v g = sphericalHeckeEigenvalue₂ v t g := by
  rw [evalDatum_eq_localEigenvalue, show x v = ps t from funext hx, localEigenvalue_powerSum_eq_heckeEigenvalue v g ht]

theorem heckeEigenvalue_minuscule₂ [NeZero r] (v : RamanujanSelberg.Pl k) {t : Fin r → ℂ} (ht : ∀ i, t i ≠ 0) {i : ℕ} (hi : i ≤ r) :
    sphericalHeckeEigenvalue₂ v t (tμ r v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i))) = ArtinGaloisProofs.a12_satake.cc v t i := by
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := r) (v := v) (tμ r v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj r i)))
  rw [ArtinGaloisProofs.a12_satake.heckeEigenvalue_eq_sum_sphericalFunction v t _ hJ]
  have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := v) ht).2 i hi J hJ 1
  simp only [one_mul] at this
  rw [this, iwasawaSphericalFunction_of_integral (one_mem _), mul_one]

end lam

theorem cont_of_quot {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {p : X → Y} (hp : Continuous p) {f : Y → Z} (hf : ContinuousOn (f ∘ p) K) :
    ContinuousOn f (p '' K) := by
  rw [continuousOn_iff_isClosed]
  intro T hT
  obtain ⟨u, hu, hue⟩ := (continuousOn_iff_isClosed.1 hf) T hT
  refine ⟨p '' (u ∩ K), ((hK.inter_left hu).image hp).isClosed, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    have : x ∈ (f ∘ p) ⁻¹' T ∩ K := ⟨hy, hx⟩
    rw [hue] at this
    exact ⟨⟨x, ⟨this.1, hx⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hxu, hxK⟩, rfl⟩, -⟩
    have : x ∈ u ∩ K := ⟨hxu, hxK⟩
    rw [← hue] at this
    exact ⟨this.1, x, hxK, rfl⟩

section evc
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem continuousOn_evalDatum_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)) :
    ContinuousOn (fun x : Dat k => evX x v g) (SpectralCarrier Sg r) := by
  by_cases hv : v ∈ Sg
  · refine (continuousOn_const (c := evX (0 : Dat k) v g)).congr fun x hx => ?_
    simp only [evalDatum_eq_localEigenvalue, hx.1 v hv]; rfl
  · have hF : ContinuousOn (Fv' v g) (ps '' Ann v r) := by
      refine cont_of_quot (ann_compact v) ps_cont ?_
      refine ((continuousOn_heckeEigenvalue v g).mono fun t ht => ann_ne ht).congr fun t ht => ?_
      exact localEigenvalue_powerSum_eq_heckeEigenvalue v g (ann_ne ht)
    refine hF.comp (continuous_apply v).continuousOn fun x hx => ?_
    obtain ⟨t, ht, e⟩ := hx.2 v hv
    exact ⟨t, ht, funext fun m => (e m).symm⟩

theorem continuousOn_evalHeckeWord_spectralCarrier (Sg : Finset (RamanujanSelberg.Pl k)) (l : LocalElementWord k r) : ContinuousOn (fun x : Dat k => evW l x) (SpectralCarrier Sg r) := by
  induction l with
  | nil => exact continuousOn_const
  | cons p l ih =>
    have e : (fun x : Dat k => evW (p :: l) x) = fun x => evX x p.1 p.2⁻¹ * evW l x := funext fun x => by
      simp [evW]
    rw [e]; exact (continuousOn_evalDatum_spectralCarrier Sg p.1 _).mul ih

end evc

section det
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

instance cPl : Countable (RamanujanSelberg.Pl k) := SymplecticTransfer.countPl

example : BorelSpace (Dat k) := inferInstance
example : TopologicalSpace.PseudoMetrizableSpace (Dat k) := inferInstance

variable {Sg : Finset (RamanujanSelberg.Pl k)} {n : ℕ} {c : Fin n → ℂ} {ν : Fin n → Measure (Dat k)} {d : Fin n → Dat k → ℂ}

theorem measurableSet_spectralCarrier : MeasurableSet (SpectralCarrier Sg r) := (isCompact_spectralCarrier Sg).isClosed.measurableSet

end det
end ArtinGaloisProofs.HeckeSpectralMeasurePair
