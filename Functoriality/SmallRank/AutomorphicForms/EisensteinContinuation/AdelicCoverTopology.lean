import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.LocalBounds
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.Heights.RationalPoints.BoundedHeightCount
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation
@[instance_reducible] def subgroupFilterBasis {G ι : Type} [Group G] [Nonempty ι] (U : ι → Subgroup G) (h1 : ∀ i j, ∃ k, U k ≤ U i ⊓ U j)
    (h2 : ∀ x i, ∃ k, ∀ y ∈ U k, x * y * x⁻¹ ∈ U i) : GroupFilterBasis G where
  sets := Set.range fun i => (U i : Set G)
  nonempty := Set.range_nonempty _
  inter_sets := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := h1 i j
    exact ⟨_, ⟨k, rfl⟩, fun x hx => hk hx⟩
  one' := by rintro _ ⟨i, rfl⟩; exact one_mem _
  mul' := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact mul_mem ha hb⟩
  inv' := by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, fun x hx => inv_mem hx⟩
  conj' := by
    rintro x _ ⟨i, rfl⟩
    obtain ⟨k, hk⟩ := h2 x i
    exact ⟨_, ⟨k, rfl⟩, hk⟩
theorem hasBasis_nhds_one_groupFilterBasis {G ι : Type} [Group G] [Nonempty ι] (U : ι → Subgroup G) (h1 h2) :
    (@nhds G (subgroupFilterBasis U h1 h2).topology 1).HasBasis (fun _ => True) fun i => (U i : Set G) := by
  refine ⟨fun t => ((subgroupFilterBasis U h1 h2).nhds_one_hasBasis.mem_iff).trans ⟨?_, ?_⟩⟩
  · rintro ⟨_, ⟨i, rfl⟩, h⟩; exact ⟨i, trivial, h⟩
  · rintro ⟨i, -, h⟩; exact ⟨_, ⟨i, rfl⟩, h⟩
section loc
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ)
def LiftedCongruenceSubgroup (m : ℕ) : Subgroup N.G := ((Kvc n v m).comap N.K'.subtype).map N.s
theorem mem_liftedCongruenceSubgroup_iff {m x} : x ∈ LiftedCongruenceSubgroup N m ↔ ∃ j : N.K', j.1 ∈ Kvc n v m ∧ x = N.s j :=
  ⟨fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩, fun ⟨j, a, b⟩ => ⟨j, a, b.symm⟩⟩
theorem Lv_antitone {m m'} (h : m ≤ m') : LiftedCongruenceSubgroup N m' ≤ LiftedCongruenceSubgroup N m := fun _ ⟨j, a, b⟩ => ⟨j, Kvc_anti h a, b⟩
theorem ev_Kvc (m) : ∀ᶠ k : N.K' in 𝓝 1, k.1 ∈ Kvc n v m :=
  continuous_subtype_val.continuousAt.eventually ((Kvc_open m).mem_nhds (one_mem _))
theorem exists_Kvc {p : N.K' → Prop} (h : ∀ᶠ k in 𝓝 1, p k) :
    ∃ m, (∀ g ∈ Kvc n v m, g ∈ N.K') ∧ ∀ k : N.K', k.1 ∈ Kvc n v m → p k := by
  obtain ⟨m, -, hm⟩ := Kvc_basis.mem_iff.1 (ev_G N h)
  exact ⟨m, fun g hg => let ⟨k, e, _⟩ := hm hg; e ▸ k.2,
    fun k hk => let ⟨k', e, a⟩ := hm hk; Subtype.ext e ▸ a⟩
theorem exists_conj_mem_Lv (x : N.G) (m) : ∃ k, ∀ y ∈ LiftedCongruenceSubgroup N k, x * y * x⁻¹ ∈ LiftedCongruenceSubgroup N m := by
  obtain ⟨k, -, hk⟩ := exists_Kvc N (LA.ev_conj N x (ev_Kvc N m))
  refine ⟨k, fun y hy => ?_⟩
  obtain ⟨j, a, rfl⟩ := (mem_liftedCongruenceSubgroup_iff N).1 hy
  obtain ⟨k', b, c⟩ := hk j a
  exact (mem_liftedCongruenceSubgroup_iff N).2 ⟨k', b, by rw [c]; group⟩
@[instance_reducible] def localLevelFilterBasis : GroupFilterBasis N.G := subgroupFilterBasis (LiftedCongruenceSubgroup N)
  (fun i j => ⟨max i j, le_inf (Lv_antitone N (le_max_left _ _)) (Lv_antitone N (le_max_right _ _))⟩) (exists_conj_mem_Lv N)
scoped instance topL : TopologicalSpace N.G := (localLevelFilterBasis N).topology
scoped instance tgL : IsTopologicalGroup N.G := (localLevelFilterBasis N).isTopologicalGroup
theorem basisL : (𝓝 (1 : N.G)).HasBasis (fun _ => True) fun m => (LiftedCongruenceSubgroup N m : Set N.G) := hasBasis_nhds_one_groupFilterBasis _ _ _
theorem isOpenQuotientMap_localProj : IsOpenQuotientMap N.pr := by
  refine ⟨N.surj, continuous_of_continuousAt_one _ ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_⟩
  · rw [ContinuousAt, map_one, (basisL N).tendsto_iff Kvc_basis]
    refine fun m _ => ⟨m, trivial, fun x hx => ?_⟩
    obtain ⟨j, a, rfl⟩ := (mem_liftedCongruenceSubgroup_iff N).1 hx
    rwa [N.projSection]
  · rw [((basisL N).map _).ge_iff]
    intro m _
    filter_upwards [ev_G N (ev_Kvc N m)] with g ⟨k, a, b⟩
    exact ⟨N.s k, (mem_liftedCongruenceSubgroup_iff N).2 ⟨k, b, rfl⟩, by rw [N.projSection, a]⟩
end loc
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
abbrev FinitelySupportedLevels (S0 : Finset (Pl F)) := {m : Pf F S0 → ℕ // ∀ᶠ v in cofinite, m v = 0}
instance : Nonempty (FinitelySupportedLevels S0) := ⟨⟨0, .of_forall fun _ => rfl⟩⟩
variable (M) in
def LF (m : FinitelySupportedLevels S0) : Subgroup (Ghf M) where
  carrier := {k | ∀ v, k.1.2 v ∈ LiftedCongruenceSubgroup (M v) (m.1 v)}
  one_mem' _ := one_mem _
  mul_mem' a b v := mul_mem (a v) (b v)
  inv_mem' a v := inv_mem (a v)
theorem splitting_mem_liftedCongruenceSubgroup_zero {v : Pf F S0} (h : OddUnram v.1 (ψ.loc v)) (j) : (M v).s j ∈ LiftedCongruenceSubgroup (M v) 0 :=
  (mem_liftedCongruenceSubgroup_iff _).2 ⟨j, by rw [Kvc_zero, ← ((M v).good h).1]; exact j.2, rfl⟩
theorem choose_m {p : ∀ v : Pf F S0, ℕ → Prop} (h1 : ∀ v, ∃ k, p v k) (h2 : ∀ᶠ v in cofinite, p v 0) :
    ∃ m : FinitelySupportedLevels S0, ∀ v, p v (m.1 v) := by
  classical
  refine ⟨⟨fun v => if p v 0 then 0 else (h1 v).choose, h2.mono fun v h => if_pos h⟩, fun v => ?_⟩
  dsimp only
  split_ifs with h
  exacts [h, (h1 v).choose_spec]
variable (M) in
@[instance_reducible] def finiteAdelicLevelFilterBasis : GroupFilterBasis (Ghf M) := subgroupFilterBasis (LF M)
  (fun i j => ⟨⟨fun v => max (i.1 v) (j.1 v), (i.2.and j.2).mono fun v h => by simp [h.1, h.2]⟩, fun x hx =>
    ⟨fun v => Lv_antitone _ (le_max_left _ _) (hx v), fun v => Lv_antitone _ (le_max_right _ _) (hx v)⟩⟩)
  (fun x i => by
    obtain ⟨m, hm⟩ := choose_m (p := fun v k => ∀ y ∈ LiftedCongruenceSubgroup (M v) k, x.1.2 v * y * (x.1.2 v)⁻¹ ∈ LiftedCongruenceSubgroup (M v) (i.1 v))
      (fun v => exists_conj_mem_Lv _ _ _) (by
        filter_upwards [ae_good ψ, Ghf_ae x, i.2] with v a ⟨κ, b⟩ c y hy
        obtain ⟨j, -, rfl⟩ := (mem_liftedCongruenceSubgroup_iff _).1 hy
        rw [b, c, ← map_inv, ← map_mul, ← map_mul]
        exact splitting_mem_liftedCongruenceSubgroup_zero a _)
    exact ⟨m, fun y hy v => hm v _ (hy v)⟩)
scoped instance topF : TopologicalSpace (Ghf M) := (finiteAdelicLevelFilterBasis M).topology
scoped instance tgF : IsTopologicalGroup (Ghf M) := (finiteAdelicLevelFilterBasis M).isTopologicalGroup
theorem basisF : (𝓝 (1 : Ghf M)).HasBasis (fun _ => True) fun m => (LF M m : Set (Ghf M)) := hasBasis_nhds_one_groupFilterBasis _ _ _
def prF : Ghf M →* FiniteAdelicSymplecticGroup F S0 n := (MonoidHom.fst _ _).comp (Ghf M).subtype
theorem isOpenQuotientMap_finiteProj : IsOpenQuotientMap (prF (M := M)) := by
  refine ⟨exists_Ghf, continuous_of_continuousAt_one _ ?_, IsTopologicalGroup.isOpenMap_iff_nhds_one.2 ?_⟩
  · rw [ContinuousAt, map_one]
    intro U hU
    obtain ⟨m, h1, h2⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hU
    refine mem_map.2 (mem_of_superset (basisF.mem_of_mem (i := ⟨m, h1⟩) trivial) fun x hx => h2 _ fun v => ?_)
    obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 (hx v)
    have := finiteCover_proj_component x v
    rw [b, Mp.projSection] at this
    exact this ▸ a
  · rw [(basisF.map _).ge_iff]
    intro m _
    have hJ : IsOpenLevelFamily (M := M) fun v => (Kvc n v.1 (m.1 v)).comap (M v).K'.subtype :=
      ⟨fun v => (Kvc_open _).preimage continuous_subtype_val, by
        filter_upwards [ae_good ψ, m.2] with v a c
        refine eq_top_iff.2 fun j _ => ?_
        rw [c, Subgroup.mem_comap, Kvc_zero, ← ((M v).good a).1]; exact j.2⟩
    filter_upwards [ev_glob 1 hJ] with g ⟨y, k, e1, _, e3, e4⟩
    rw [mul_one, one_mul] at e4
    exact ⟨k, fun v => (mem_liftedCongruenceSubgroup_iff _).2 (e3 v), e4 ▸ e1⟩
theorem isOpenQuotientMap_adelicProj : IsOpenQuotientMap (prH C M) :=
  (isOpenQuotientMap_realCover_pr.prodMap (IsOpenQuotientMap.piMap fun v => isOpenQuotientMap_localProj (C.fin v))).prodMap isOpenQuotientMap_finiteProj
theorem continuous_adelicProj : Continuous (prH C M) := isOpenQuotientMap_adelicProj.continuous
theorem genFn_cont {f : AdelicMetaplecticGroup C M → ℂ} (h : GenFn C M f) : Continuous f := by
  obtain ⟨-, a2, J0, J, a3, a4, a5, a6⟩ := h
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h0 : ∀ᶠ k : ∀ v, (C.fin v).G in 𝓝 1, ∀ v, ∃ j ∈ J0 v, k v = (C.fin v).s j :=
    eventually_all.2 fun v => by
      obtain ⟨m, -, hm⟩ := exists_Kvc (C.fin v) (p := (· ∈ J0 v)) ((a3 v).mem_nhds (one_mem _))
      refine ((continuous_apply v).tendsto' 1 1 rfl).eventually
        (p := fun y => ∃ j ∈ J0 v, y = (C.fin v).s j) ?_
      filter_upwards [(basisL (C.fin v)).mem_of_mem (i := m) trivial] with y hy
      obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 hy
      exact ⟨j, hm j a, b⟩
  have h1 : ∀ᶠ k : Ghf M in 𝓝 1, ∀ v, ∃ j ∈ J v, k.1.2 v = (M v).s j := by
    obtain ⟨m, hm⟩ := choose_m (p := fun v k => ∀ j : (M v).K', j.1 ∈ Kvc n v.1 k → j ∈ J v)
      (fun v => (exists_Kvc (M v) (p := (· ∈ J v)) ((a4 v).mem_nhds (one_mem _))).imp fun _ h => h.2)
      (a5.mono fun v h j _ => by simp [h])
    filter_upwards [basisF.mem_of_mem (i := m) trivial] with y hy v
    obtain ⟨j, a, b⟩ := (mem_liftedCongruenceSubgroup_iff _).1 (hy v)
    exact ⟨j, hm v j a, b⟩
  have c1 : Continuous fun k : AdelicMetaplecticGroup C M => x⁻¹ * k := continuous_const_mul _
  have e : ∀ᶠ y in 𝓝 x, f (x * (((x⁻¹ * y).1.1, 1), 1)) = f y := by
    filter_upwards [((continuous_snd.comp (continuous_fst.comp c1)).tendsto' x 1 (by simp)).eventually h0,
      ((continuous_snd.comp c1).tendsto' x 1 (by simp)).eventually h1] with y b c
    have := congrFun (a6 ((1, (x⁻¹ * y).1.2), (x⁻¹ * y).2) rfl b c) (x * (((x⁻¹ * y).1.1, 1), 1))
    rw [← this, rt]
    congr 1
    ext : 2 <;> simp
  exact (((a2 x).comp (continuous_fst.comp (continuous_fst.comp c1))).continuousAt).congr e
theorem desc {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {Φ : T → AdelicMetaplecticGroup C M → Y}
    (hc : Continuous fun p : T × AdelicMetaplecticGroup C M => Φ p.1 p.2)
    (hi : ∀ t x y, prH C M x = prH C M y → Φ t x = Φ t y) :
    Continuous fun p : T × GA F S0 n => Φ p.1 (liftH C M p.2) := by
  rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_adelicProj (C := C) (M := M))).continuous_comp_iff]
  exact hc.congr fun p => hi _ _ _ (metaplecticProjection_lift _).symm
end EisensteinContinuation.D
end
end
section
open MeasureTheory Filter Topology Metric
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.D
section par
variable {K P E : Type} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [T2Space K] (ν : Measure K) [IsFiniteMeasure ν]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
theorem par_cont {X V : Type} [TopologicalSpace X] [FirstCountableTopology X] [LocallyCompactSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X → K → V} (hf : Continuous f.uncurry) :
    Continuous fun x => ∫ k, f x k ∂ν := by
  simpa using continuous_parametric_integral_of_continuous (μ := ν) hf isCompact_univ
theorem cont_int {V : Type} [NormedAddCommGroup V] {g : K → V} (hg : Continuous g) : Integrable g ν :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
theorem par_smooth {p : K → P} (hp : Continuous p) (m : ℕ) : ∀ (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] (Ψ : P × E → V), ContDiff ℝ m Ψ →
    ContDiff ℝ m fun A => ∫ k, Ψ (p k, A) ∂ν := by
  induction m with
  | zero =>
    intro V _ _ _ Ψ h
    rw [Nat.cast_zero, contDiff_zero] at h ⊢
    exact par_cont ν (h.comp ((hp.comp continuous_snd).prodMk continuous_fst))
  | succ m ih =>
    intro V _ _ _ Ψ h
    rw [Nat.cast_succ] at h ⊢
    obtain ⟨Ψ', h1, h2⟩ := contDiff_succ_iff_hasFDerivAt.1 h
    have h3 : ContDiff ℝ m fun q => (Ψ' q).comp (ContinuousLinearMap.inr ℝ P E) := h1.clm_comp contDiff_const
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨_, ih _ _ h3, fun A => ?_⟩
    have c : ∀ A : E, Continuous fun k => (p k, A) := fun A => hp.prodMk continuous_const
    obtain ⟨B, hB⟩ := ((isCompact_range hp).prod (isCompact_closedBall A 1)).exists_bound_of_continuousOn
      h3.continuous.continuousOn
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (closedBall_mem_nhds A one_pos)
      (F' := fun A k => (Ψ' (p k, A)).comp (ContinuousLinearMap.inr ℝ P E)) (bound := fun _ => B)
      (.of_forall fun A => (h.continuous.comp (c A)).aestronglyMeasurable)
      (cont_int ν (h.continuous.comp (c A))) (Continuous.aestronglyMeasurable (h3.continuous.comp (c A)))
      (.of_forall fun k x hx => hB _ ⟨⟨k, rfl⟩, hx⟩) (integrable_const B)
      (.of_forall fun k x _ => (h2 (p k, x)).comp x (hasFDerivAt_prodMk_right (p k) x))
end par
theorem inj_of_close {X : Type} (V : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ V] :
    ∃ (s : Finset (V × X)) (δ : ℝ), 0 < δ ∧ ∀ T : V →ₗ[ℂ] X → ℂ,
      (∀ p ∈ s, ‖T p.1 p.2 - p.1.1 p.2‖ ≤ δ) → ∀ φ, T φ = 0 → φ = 0 := by
  classical
  have e : Submodule.span ℂ (Set.range (Subtype.val : V → X → ℂ)) = V := by simp
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (Subtype.val : V → X → ℂ))) := by rwa [e]
  obtain ⟨m, t, c, hc⟩ := SymplecticTransfer.E4.exists_lagrange_dual_expansion (Subtype.val : V → X → ℂ)
  rw [e] at hc
  set A := ∑ i, ∑ x ∈ (c i).support, ‖c i x‖
  have A0 : 0 ≤ A := by positivity
  refine ⟨Finset.univ.image t ×ˢ Finset.univ.biUnion fun i => (c i).support, 1 / (2 * (A + 1)), by positivity,
    fun T hT φ h0 => ?_⟩
  set a : Fin m → ℂ := fun j => (c j).sum fun x a => a * φ.1 x with ha
  have e1 : φ = ∑ j, a j • t j := Subtype.ext (by simpa using hc φ.1 φ.2)
  have e2 : ∀ x, ‖φ.1 x‖ ≤ ∑ j, ‖a j‖ * ‖T (t j) x - (t j).1 x‖ := fun x => by
    have : φ.1 x = -∑ j, a j * (T (t j) x - (t j).1 x) := by
      have h1 := congrFun h0 x
      have h2 := congrFun (congrArg Subtype.val e1) x
      rw [e1] at h1
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Submodule.coe_sum, Submodule.coe_smul] at h1 h2
      simp only [mul_sub, Finset.sum_sub_distrib, h1, h2]; ring
    rw [this, norm_neg]
    exact (norm_sum_le _ _).trans (le_of_eq (by simp))
  set S := ∑ j, ‖a j‖
  have S0 : 0 ≤ S := by positivity
  have e3 : S ≤ A * (S * (1 / (2 * (A + 1)))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((e2 x).trans ?_) (norm_nonneg _)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hT (t j, x) (by
      simp only [Finset.mem_product, Finset.mem_image, Finset.mem_biUnion]
      exact ⟨⟨j, by simp, rfl⟩, i, by simp, hx⟩)) (norm_nonneg _)
  have e4 : S = 0 := by
    rw [mul_one_div, ← mul_div_assoc, le_div_iff₀ (by positivity)] at e3
    nlinarith
  rw [e1]
  exact Finset.sum_eq_zero fun j _ => by
    rw [norm_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 e4 j (by simp)), zero_smul]
theorem riesz {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (B : V → V → ℂ)
    (h1 : ∀ a b c, B (a + b) c = B a c + B b c) (h2 : ∀ (z : ℂ) a c, B (z • a) c = z * B a c)
    (h3 : ∀ a b, B a b = starRingEnd ℂ (B b a)) (h4 : ∀ a, B a a = 0 → a = 0) (ℓ : V →ₗ[ℂ] ℂ) :
    ∃ e, ∀ a, ℓ a = B a e := by
  set b := Module.finBasis ℂ V
  let L : V → V →ₗ[ℂ] ℂ := fun c => ⟨⟨fun a => B a c, fun a b => h1 a b c⟩, fun z a => h2 z a c⟩
  let G : V →ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := LinearMap.pi fun i => L (b i)
  have inj : Function.Injective G := (injective_iff_map_eq_zero _).2 fun a ha => h4 a (by
    have : ∀ i, B (b i) a = 0 := fun i => by rw [h3, show B a (b i) = 0 from congrFun ha i, map_zero]
    change L a a = 0
    conv_lhs => rw [← congrArg (L a) (b.sum_repr a), map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul]; exact (congrArg _ (this i)).trans (smul_zero _))
  obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 inj
    fun i => starRingEnd ℂ (ℓ (b i))
  refine ⟨e, fun a => LinearMap.congr_fun (b.ext (f₁ := ℓ) (f₂ := L e) fun i => ?_) a⟩
  change _ = B (b i) e
  rw [h3, show B e (b i) = _ from congrFun he i]; simp
end EisensteinContinuation.D
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.D
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover E4 GlobalWeilRepresentation EisensteinContinuation.C
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n} {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ}
  {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
variable [NeZero n] {σ : GA F S0 n → AdelicMetaplecticGroup C M}
theorem npos (g : GA F S0 n) : 0 < quotientNormSp g := one_pos.trans_le (one_le_quotientNormSp g)
theorem gen_lt {h : AdelicMetaplecticGroup C M → ℂ} (hh : Gen h) (k : AdelicMetaplecticGroup C M) : Gen fun w => h (k * w) := fun z x hz => by
  dsimp only
  rw [← mul_assoc, ker_comm hz, mul_assoc, hh z _ hz]
theorem R_shift {h φ : AdelicMetaplecticGroup C M → ℂ} (hh : Gen h) (hφ : Gen φ) (x k : AdelicMetaplecticGroup C M) :
    Rop m.μ h φ (x * k) = ∫ y, h (k⁻¹ * liftH C M y) * φ (x * liftH C M y) ∂m.μ := by
  have := m.haar
  rw [Rop, ← integral_mul_left_eq_self (fun y => h (k⁻¹ * liftH C M y) * φ (x * liftH C M y)) (prH C M k)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have := (gen_lt hh k⁻¹).mul_eq (gen_lt hφ x) (x := k * liftH C M y) (y := liftH C M (prH C M k * y))
    (by rw [metaplecticProjection_mul, metaplecticProjection_lift, metaplecticProjection_lift])
  simpa [mul_assoc] using this
theorem unif {h : AdelicMetaplecticGroup C M → ℂ} (hh : IsTest f h) : ∃ K, IsCompact K ∧ ∀ δ > (0 : ℝ),
    ∀ᶠ g in 𝓝 (1 : GA F S0 n), ∃ k, prH C M k = g ∧ ∀ w, ‖h (k⁻¹ * w) - h w‖ ≤ δ ∧
      (h (k⁻¹ * w) - h w ≠ 0 → prH C M w ∈ K) ∧ (h (k⁻¹ * w) ≠ 0 → prH C M w ∈ K) := by
  obtain ⟨K, hK, e⟩ := hh.2.1
  obtain ⟨V, hV, V1⟩ := exists_compact_mem_nhds (1 : GA F S0 n)
  have g := GenFn.gen hh.1
  have c := genFn_cont hh.1
  refine ⟨V * K ∪ K, (hV.mul hK).union hK, fun δ hδ => ?_⟩
  have gs : ∀ k, Gen fun w => h (k⁻¹ * w) - h w := fun k z x hz => by
    have := gen_lt g k⁻¹ z x hz
    dsimp only at this ⊢
    rw [this, g z x hz, smul_sub]
  have cN := desc (Φ := fun (k : AdelicMetaplecticGroup C M) w => ‖h (k⁻¹ * w) - h w‖) (by fun_prop)
    fun k x y p => (gs k).norm_eq p
  have ev : ∀ᶠ k in 𝓝 (1 : AdelicMetaplecticGroup C M), ∀ y ∈ V * K ∪ K, ‖h (k⁻¹ * liftH C M y) - h (liftH C M y)‖ < δ :=
    ((hV.mul hK).union hK).eventually_forall_of_forall_eventually fun y _ =>
      cN.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have ev2 : ∀ᶠ k in 𝓝 (1 : AdelicMetaplecticGroup C M), prH C M k ∈ V := continuous_adelicProj.continuousAt.eventually (by rwa [metaplecticProjection_one])
  have := isOpenQuotientMap_adelicProj.isOpenMap.image_mem_nhds (ev.and ev2)
  rw [metaplecticProjection_one] at this
  filter_upwards [this] with _ ⟨k, ⟨a, b⟩, hk⟩
  refine ⟨k, hk, fun w => ?_⟩
  have s1 : h (k⁻¹ * w) ≠ 0 → prH C M w ∈ V * K ∪ K := fun h0 =>
    .inl ⟨_, b, _, e _ h0, by simp [metaplecticProjection_mul, metaplecticProjection_inv]⟩
  have s2 : h (k⁻¹ * w) - h w ≠ 0 → prH C M w ∈ V * K ∪ K := fun h0 => by
    by_cases h1 : h w = 0
    · exact s1 (by simpa [h1] using h0)
    · exact .inr (e _ h1)
  refine ⟨?_, s2, s1⟩
  by_cases h0 : h (k⁻¹ * w) - h w = 0
  · rw [h0, norm_zero]; exact hδ.le
  · exact ((gs k).norm_eq (metaplecticProjection_lift _).symm).trans_le (a _ (s2 h0)).le
end EisensteinContinuation.D
end
end
