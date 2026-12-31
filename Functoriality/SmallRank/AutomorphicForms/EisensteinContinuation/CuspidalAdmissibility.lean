import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CasimirOperator
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.NormOneProjection
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.HeckeOperators
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.Levels
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.AdelicHeight
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.M
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  [DecidableEq (InfinitePlace F)]
abbrev ArchimedeanMatrices (F : Type) [Field F] (n : ℕ) := RealMatrixProduct (InfinitePlace F) (Fin n)
def ArchimedeanInvertibleSet (F : Type) [Field F] (n : ℕ) : Set (ArchimedeanMatrices F n) := {a | ∀ w, (of (a w)).det ≠ 0}
def coR (m : Matrix (Fin n) (Fin n) (RR F S0)) : ArchimedeanMatrices F n := fun w i k => (m i k).1 w
def sn (m : Matrix (Fin n) (Fin n) (RR F S0)) := m.map (RingHom.snd _ _)
def mx (S0 : Finset (Pl F)) (a : ArchimedeanMatrices F n) : Matrix (Fin n) (Fin n) (RR F S0) :=
  of fun i k => (fun w => a w i k, (1 : Matrix (Fin n) (Fin n) _) i k)
theorem realCoordinates_mul (x y : Matrix (Fin n) (Fin n) (RR F S0)) : coR (x * y) = mul (coR x) (coR y) := by
  funext w i k; simp [coR, mul, Matrix.mul_apply, Prod.fst_sum]
theorem realCoordinates_one : coR (1 : Matrix (Fin n) (Fin n) (RR F S0)) = one _ _ := by
  funext w i k; simp only [coR, one, Matrix.one_apply]; split_ifs <;> rfl
theorem semilocalMatrixComponent_mul (x y : Matrix (Fin n) (Fin n) (RR F S0)) : sn (x * y) = sn x * sn y := Matrix.map_mul
theorem semilocalMatrixComponent_one : sn (1 : Matrix (Fin n) (Fin n) (RR F S0)) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
theorem sn_mx_eq_one (a : ArchimedeanMatrices F n) : sn (mx S0 a) = 1 := rfl
theorem m_ext {x y : Matrix (Fin n) (Fin n) (RR F S0)} (h : coR x = coR y) (h' : sn x = sn y) : x = y :=
  Matrix.ext fun i k => Prod.ext (funext fun w => congrFun (congrFun (congrFun h w) i) k) (congrFun (congrFun h' i) k)
theorem AR_ext_of_apply_eq {a b : ArchimedeanMatrices F n} (h : ∀ w, of (a w) = of (b w)) : a = b := funext h
theorem exists_inverse_mem_UA {a : ArchimedeanMatrices F n} (h : a ∈ ArchimedeanInvertibleSet F n) : ∃ a' ∈ ArchimedeanInvertibleSet F n, mul a a' = one _ _ ∧ mul a' a = one _ _ :=
  ⟨fun w => of.symm (of (a w))⁻¹, fun w => (isUnit_nonsing_inv_det _ (h w).isUnit).ne_zero,
    AR_ext_of_apply_eq fun w => by rw [of_mul, of_one]; exact mul_nonsing_inv _ (h w).isUnit,
    AR_ext_of_apply_eq fun w => by rw [of_mul, of_one]; exact nonsing_inv_mul _ (h w).isUnit⟩
open Classical in
def eA (S0 : Finset (Pl F)) (a : ArchimedeanMatrices F n) : GL (Fin n) (RR F S0) := if h : a ∈ ArchimedeanInvertibleSet F n then
  ⟨mx S0 a, mx S0 (exists_inverse_mem_UA h).choose,
    m_ext (by rw [realCoordinates_mul, realCoordinates_one]; exact (exists_inverse_mem_UA h).choose_spec.2.1) (by rw [semilocalMatrixComponent_mul, sn_mx_eq_one, sn_mx_eq_one, semilocalMatrixComponent_one, one_mul]),
    m_ext (by rw [realCoordinates_mul, realCoordinates_one]; exact (exists_inverse_mem_UA h).choose_spec.2.2) (by rw [semilocalMatrixComponent_mul, sn_mx_eq_one, sn_mx_eq_one, semilocalMatrixComponent_one, one_mul])⟩
  else 1
variable [NeZero n]
def iR : GL (Fin n) (RR F S0) →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inl _ _)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {π : NormOneAdelicGL F S0 n →* (H →L[ℂ] H)}
end EisensteinContinuation.M
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
def iR : GL (Fin n) (RR F S0) →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inl _ _)
def iF : FiniteAdelicGL₅ F S0 n →* NormOneAdelicGL F S0 n := E2.pjH.comp (MonoidHom.inr _ _)
theorem continuous_finiteInclusion : Continuous (iF : FiniteAdelicGL₅ F S0 n → _) := E2.continuous_normOneProjection₂.comp (Continuous.prodMk_right 1)
theorem iRF (a : AdelicGL F S0 (Fin n)) : pj a = iR a.1 * iF a.2 := by
  show _ = pj (a.1, 1) * pj (1, a.2)
  rw [← E2.normOneProjection_mul]; simp
abbrev μR (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  haarAny (GL (Fin n) (RR F S0))
instance : SFinite (μR F S0 n) :=
  have : SigmaCompactSpace (GL (Fin n) (RR F S0)) := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaFinite (μR F S0 n) := Measure.IsHaarMeasure.sigmaFinite _
  inferInstance
variable (hρ : l.Cusp ρ)
abbrev π (g : NormOneAdelicGL F S0 n) : HS hρ.1 →L[ℂ] HS hρ.1 := π0 hρ.1 g
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
variable {K : Subgroup H} (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (T : Submodule ℂ (K → ℂ))
variable (σ) in
def CompactTypeSubmodule₂ : Submodule ℂ σ where
  carrier := {φ | ∀ a, (fun κ : K => φ.1 (a * κ.1)) ∈ T}
  zero_mem' _ := T.zero_mem
  add_mem' h h' a := T.add_mem (h a) (h' a)
  smul_mem' c _ h a := T.smul_mem c (h a)
include hD in
theorem expand [FiniteDimensional ℂ T] : ∃ (m : ℕ) (p : Fin m → CompactTypeSubmodule₂ σ T × H)
    (ψ : Fin m → σ →ₗ[ℂ] σ) (C : ℝ), (∀ i φ, ‖jH hσ (ψ i φ)‖ ≤ C * ‖jH hσ φ‖) ∧
    ∀ φ ∈ CompactTypeSubmodule₂ σ T, ∀ κ : K, rtL hσ κ.1 φ = ∑ i, (p i).1.1.1 ((p i).2 * κ.1) • ψ i φ := by
  let g : CompactTypeSubmodule₂ σ T × H → K → ℂ := fun p κ => p.1.1.1 (p.2 * κ.1)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range g)) :=
    Submodule.finiteDimensional_of_le (S₂ := T) (Submodule.span_le.2 (by rintro _ ⟨p, rfl⟩; exact p.1.2 p.2))
  obtain ⟨m, t, c, hc⟩ := E4.exists_lagrange_dual_expansion g
  refine ⟨m, t, fun i => ∑ x ∈ (c i).support, c i x • rtL hσ x.1, ∑ i, ∑ x ∈ (c i).support, ‖c i x‖,
    fun i φ => ?_, fun φ hφ κ => Subtype.ext (funext fun a => ?_)⟩
  · rw [LinearMap.sum_apply, map_sum]
    refine (norm_sum_le _ _).trans ?_
    simp only [LinearMap.smul_apply, map_smul, norm_smul, norm_hilbertEmbedding_rightTranslate hσ hD, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ x ∈ (c i).support, ‖c i x‖)
      (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)
  · have := congrFun (hc _ (Submodule.subset_span ⟨(⟨φ, hφ⟩, a), rfl⟩)) κ
    refine this.trans ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
variable (K) in
def CompactTranslateSpan₂ (φ : σ) : Submodule ℂ σ := Submodule.span ℂ (Set.range fun κ : K => rtL hσ κ.1 φ)
include hD in
theorem finiteDimensional_UK [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ σ T) : FiniteDimensional ℂ (CompactTranslateSpan₂ K hσ φ) := by
  obtain ⟨m, p, ψ, C, -, he⟩ := expand hσ hD T
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i => ψ i φ)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range fun i => ψ i φ))
    (Submodule.span_le.2 ?_)
  rintro _ ⟨κ, rfl⟩
  dsimp only
  rw [he φ h κ]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
variable (K) in
theorem self_mem_UK (φ : σ) : φ ∈ CompactTranslateSpan₂ K hσ φ :=
  Submodule.subset_span ⟨1, Subtype.ext (funext fun x => congrArg φ.1 (mul_one x))⟩
theorem fd_coord {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Type} [AddCommGroup A] [Module ℂ A]
    [FiniteDimensional ℂ A] (j : A →ₗ[ℂ] E) (hj : Function.Injective j) (f : A →ₗ[ℂ] ℂ) :
    ∃ C, 0 ≤ C ∧ ∀ u, ‖f u‖ ≤ C * ‖j u‖ := by
  let g := LinearMap.toContinuousLinearMap (f ∘ₗ (LinearEquiv.ofInjective j hj).symm.toLinearMap)
  refine ⟨‖g‖, g.opNorm_nonneg, fun u => ?_⟩
  have := g.le_opNorm (LinearEquiv.ofInjective j hj u)
  simpa [g] using this
theorem fd_near' {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {A : Type} [AddCommGroup A] [Module ℂ A]
    (U : Submodule ℂ A) (hU : FiniteDimensional ℂ U) (j : A →ₗ[ℂ] E) (hj : Function.Injective j) {X : Type}
    {L : Filter X} (π : X → E →L[ℂ] E) (hπ : ∀ v (δ : ℝ), 0 < δ → ∀ᶠ x in L, ‖π x v - v‖ ≤ δ) :
    ∀ᶠ x in L, ∀ u ∈ U, ‖π x (j u) - j u‖ ≤ 1 / 2 * ‖j u‖ := by
  set b := Module.finBasis ℂ U
  choose C C0 hC using fun i => fd_coord (j ∘ₗ U.subtype) (hj.comp U.injective_subtype)
    (b.coord i)
  set S := ∑ i, C i
  have S0' : 0 ≤ S := Finset.sum_nonneg fun i _ => C0 i
  filter_upwards [eventually_all.2 fun i => hπ (j (b i).1) (1 / 2 / (S + 1)) (by positivity)]
    with x hx u hu
  have e : j u = ∑ i, b.coord i ⟨u, hu⟩ • j (b i).1 := by
    have := congrArg (j ∘ₗ U.subtype) (b.sum_repr ⟨u, hu⟩)
    rw [map_sum] at this
    simp only [map_smul] at this
    exact this.symm
  have : ‖π x (j u) - j u‖ ≤ ∑ i, C i * ‖j u‖ * (1 / 2 / (S + 1)) := by
    conv_lhs => rw [e, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, ← smul_sub, norm_smul]
    exact mul_le_mul (hC i ⟨u, hu⟩) (hx i) (norm_nonneg _) (mul_nonneg (C0 i) (norm_nonneg _))
  refine this.trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (j u)]
include hD in
theorem fd_near (U : Submodule ℂ σ) (hU : FiniteDimensional ℂ U) :
    ∀ᶠ x in 𝓝 (1 : H), ∀ u ∈ U, ‖π0 hσ x (jH hσ u) - jH hσ u‖ ≤ 1 / 2 * ‖jH hσ u‖ :=
  fd_near' (A := σ) U hU (jH hσ) (hilbertEmbedding_injective hσ hD) (π0 hσ) (π0_near hσ hD)
include hD in
theorem nss {J : Type} [Group J] (i : J →* H) (hi : ∀ k, i k ∈ K) (φ : σ)
    (hJ : ∀ k, ∀ u ∈ CompactTranslateSpan₂ K hσ φ, ‖π0 hσ (i k) (jH hσ u) - jH hσ u‖ ≤ 1 / 2 * ‖jH hσ u‖) (k : J) :
    rt (i k) φ.1 = φ.1 := by
  set v := jH hσ φ
  have key : ∀ N : ℕ, ∀ k, ‖π0 hσ (i k) v - v‖ ≤ (2 / 3) ^ N * (2 * ‖v‖) := by
    intro N
    induction N with
    | zero =>
      intro k
      have := π0_norm hσ hD (i k) v
      rw [pow_zero, one_mul]; linarith [norm_sub_le (π0 hσ (i k) v) v]
    | succ N ih =>
      intro k
      have m1 : rtL hσ (i k) φ - φ ∈ CompactTranslateSpan₂ K hσ φ := sub_mem
        (Submodule.subset_span ⟨⟨_, hi k⟩, rfl⟩) (self_mem_UK K hσ φ)
      have h1 := hJ k _ m1
      rw [map_sub, ← π0_j hσ hD] at h1
      have h2 := ih (k * k)
      rw [map_mul, π0_mul hσ hD] at h2
      set w := π0 hσ (i k) v - v with hw
      have e : w + w = (π0 hσ (i k) (π0 hσ (i k) v) - v) - (π0 hσ (i k) w - w) := by
        rw [hw, map_sub]; abel
      have h3 : ‖w + w‖ = 2 * ‖w‖ := by rw [← two_smul ℂ w, norm_smul]; simp
      have h4 := norm_sub_le (π0 hσ (i k) (π0 hσ (i k) v) - v) (π0 hσ (i k) w - w)
      rw [← e, h3] at h4
      rw [pow_succ]; linarith
  have lim : Tendsto (fun N : ℕ => (2 / 3 : ℝ) ^ N * (2 * ‖v‖)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_const
      (2 * ‖v‖)
  have z := norm_le_zero_iff.1 (ge_of_tendsto' lim fun N => key N k)
  rw [sub_eq_zero, π0_j hσ hD] at z
  exact congrArg Subtype.val (hilbertEmbedding_injective hσ hD z)
end EisensteinContinuation.N
end
end
section
open MeasureTheory Filter Topology Pointwise
open scoped ENNReal InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer WhittakerL2Bounds
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
  {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] (ν : Measure X) [IsFiniteMeasureOnCompacts ν] [SFinite ν] [ν.IsMulLeftInvariant]
  {j : X →* H} {α : X → ℂ} (hj : Continuous j) (hα : Continuous α) (hs : HasCompactSupport α)
include hD in
theorem near_of {x y z : H} (e : x = y * z) {v : HS hσ} (h : π0 hσ z v = v) : π0 hσ x v = π0 hσ y v := by
  rw [e, π0_mul hσ hD, h]
end EisensteinContinuation.N
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
open EisensteinContinuation.D
variable (hρ : l.Cusp ρ) (T : Submodule ℂ (LeviMaximalCompact (F := F) S0 n → ℂ))
theorem mem_KL {a : AdelicGL F S0 (Fin n)} (h : mA a ∈ AdelicMaximalCompactSp S0 n) : (pj a).1 = a ∧ pj a ∈ LeviMaximalCompact S0 n := by
  have h1 : abDet a = 1 := by
    have := AdelicThetaCover.adelicHeight_mul_of_mem_KA 1 h
    have e1 := AdelicThetaCover.adelicIwasawaHeight_eq_absDet a (one_mem _) (AdelicThetaCover.one_mem_KA (F := F) (S0 := S0) (n := n))
    have e2 := AdelicThetaCover.adelicIwasawaHeight_eq_absDet 1 (one_mem _) (AdelicThetaCover.one_mem_KA (F := F) (S0 := S0) (n := n))
    rw [AdelicThetaCover.adelicSiegelLevi_one, abDet_one] at e2
    simp only [mul_one, one_mul] at this e1 e2
    rw [← e1, this, e2]
  have e : (pj a).1 = a := congrArg Subtype.val (E2.normOneProjection_of_mem (mem_normOneAdelicGL_iff.2 h1))
  refine ⟨e, ?_⟩
  show mA (pj a).1 ∈ AdelicMaximalCompactSp S0 n
  rwa [e]
theorem finiteInclusion_mem_compactSubgroup {h : FiniteAdelicGL₅ F S0 n} (hh : h ∈ KfL S0 (Fin n) 0) : iF h ∈ LeviMaximalCompact S0 n := (mem_KL (a := (1, h)) (by
  rw [E4.mA_one_finite_eq]
  exact ⟨fun _ => one_mem _, fun _ => one_mem _, mem_Kf.2 fun v => by
    rw [spMap_siegelLevi]; exact siegelLevi_mem_Kv_iff.2 (mem_adelicCongruenceGL_zero_iff.1 hh v)⟩)).2
include hρ in
theorem level [FiniteDimensional ℂ T] {φ} (h : φ ∈ CompactTypeSubmodule₂ ρ T) : ∃ m : Pf F S0 → ℕ, (∀ᶠ v in cofinite, m v = 0) ∧
    ∀ k ∈ KfL S0 (Fin n) m, rt (iF k) φ.1 = φ.1 := by
  have := finiteDimensional_UK hρ.1 l.m.fd T h
  obtain ⟨m, hm, hJ⟩ := exists_adelicCongruenceGL_subset_of_nhds_one ((continuous_finiteInclusion.tendsto' 1 1 (map_one _)).eventually
    (fd_near hρ.1 l.m.fd (CompactTranslateSpan₂ (LeviMaximalCompact S0 n) hρ.1 φ) this))
  exact ⟨m, hm, fun k hk => nss hρ.1 l.m.fd (iF.comp (KfL S0 (Fin n) m).subtype)
    (fun k => finiteInclusion_mem_compactSubgroup (antitone_adelicCongruenceGL zero_le k.2)) φ (fun k => hJ k.1 k.2) ⟨k, hk⟩⟩
end EisensteinContinuation.N
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.N
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} [NeZero n]
  {l : LeviMeasureData F S0 n} [l.m.μ.IsHaarMeasure] [l.m.μ.IsMulRightInvariant] {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
variable (hρ : l.Cusp ρ)
variable {η : GL (Fin n) (RR F S0) → ℂ} (hη : Test η)
theorem split (x : NormOneAdelicGL F S0 n) : x = iR x.1.1 * iF x.1.2 := by rw [← iRF, E2.normOneProjection_coe]
end EisensteinContinuation.N
end
end
