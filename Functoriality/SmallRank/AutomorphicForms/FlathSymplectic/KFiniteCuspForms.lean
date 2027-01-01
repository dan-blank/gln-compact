import Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Functoriality.SmallRank.AutomorphicForms.CuspFormDecay.GeneralLinear
import Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Functoriality.SmallRank.Statements.SymplecticTransfer.WhittakerUniqueness
section
open NumberField IsDedekindDomain
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
theorem int3 {A B C : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B] [Group C] [TopologicalSpace C]
    [IsTopologicalGroup C] [LocallyCompactSpace C] [MeasurableSpace C] [BorelSpace C] [SecondCountableTopology C]
    (π : UnitaryContinuousRep ((A × B) × C)) (μ : Measure ((A × B) × C)) [μ.IsHaarMeasure] (ν : Measure A) [ν.IsHaarMeasure]
    {J : Subgroup (B × C)} (Jo : IsOpen (J : Set (B × C))) (Jc : IsCompact (J : Set (B × C))) {x : π.E}
    (hJ : ∀ k ∈ J, π.ρ ((1, k.1), k.2) x = x) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a : A → ℂ,
    ∫ g, (a g.1.1 * (J : Set (B × C)).indicator 1 (g.1.2, g.2)) • π.ρ g x ∂μ = c • ∫ g, a g • π.ρ ((g, 1), 1) x ∂ν := by
  obtain ⟨ν3, h3, rfl⟩ := haar_prod' μ (ν.prod (Measure.haar : Measure B))
  set ν' := (Measure.haar : Measure B).prod ν3
  have p : 0 < ν'.real J := ENNReal.toReal_pos (Jo.measure_pos ν' ⟨1, J.one_mem⟩).ne' Jc.measure_lt_top.ne
  refine ⟨ν'.real J, by exact_mod_cast p.ne', fun a => ?_⟩
  let G : (B × C) × A → π.E := fun z => (J : Set (B × C)).indicator (1 : B × C → ℂ) z.1 • (a z.2 • π.ρ ((z.2, 1), 1) x)
  have e : ∀ g : (A × B) × C, (a g.1.1 * (J : Set (B × C)).indicator 1 (g.1.2, g.2)) • π.ρ g x =
      G (MeasurableEquiv.prodAssoc g).swap := fun g => by
    show _ = (J : Set (B × C)).indicator (1 : B × C → ℂ) (g.1.2, g.2) • (a g.1.1 • π.ρ ((g.1.1, 1), 1) x)
    by_cases h : (g.1.2, g.2) ∈ J
    · have : π.ρ g x = π.ρ ((g.1.1, 1), 1) x := by
        conv_rhs => rw [← hJ _ h, ← π.mul]
        simp
      rw [this, Set.indicator_of_mem h, Pi.one_apply, mul_one, one_smul]
    · rw [Set.indicator_of_notMem h, mul_zero, zero_smul, zero_smul]
  simp only [e]
  rw [(measurePreserving_prodAssoc _ _ _).integral_comp' (fun z => G z.swap), integral_prod_swap]
  refine (integral_prod_smul _ (fun z => a z • π.ρ ((z, 1), 1) x)).trans ?_
  rw [integral_indicator Jo.measurableSet]
  simp [ν']
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem hasCompactOpenSubgroupBasis_local (v : Pl F) : HasCompactOpenSubgroupBasis (Sp n (Fv F v)) := fun U hU =>
  let ⟨m, h⟩ := exists_Kvc hU; ⟨Kvc n v m, Kvc_open m, Kvc_compact m, h⟩
theorem lgf : HasCompactOpenSubgroupBasis (FiniteAdelicSymplecticGroup F S0 n) := fun U hU =>
  let ⟨m, a, h⟩ := exists_adelicCongruenceSp_subset_of_nhds_one hU; ⟨KfG S0 n m, isOpen_adelicCongruenceSp a, isCompact_adelicCongruenceSp m, h⟩
theorem lgS : HasCompactOpenSubgroupBasis (GS F S0 n) := LGrp.pi fun v => hasCompactOpenSubgroupBasis_local v.1
abbrev ArchimedeanSymplecticGroup (F : Type) [Field F] (n : ℕ) := InfinitePlace F → Sp n ℝ
abbrev ArchimedeanMaximalCompactSp (F : Type) [Field F] (n : ℕ) : Subgroup (ArchimedeanSymplecticGroup F n) := Subgroup.pi Set.univ fun _ => Kre n
def archimedeanInclusionSp : ArchimedeanSymplecticGroup F n →* GA F S0 n := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
def nonarchimedeanInclusionSp : GS F S0 n × FiniteAdelicSymplecticGroup F S0 n →* GA F S0 n := (MonoidHom.inr _ _).prodMap (MonoidHom.id _)
abbrev jR : SAdicSymplecticGroup F S0 n →* GA F S0 n := MonoidHom.inl _ _
abbrev finiteAdelicInclusionSp : FiniteAdelicSymplecticGroup F S0 n →* GA F S0 n := MonoidHom.inr _ _
theorem flI : Fl (archimedeanInclusionSp (S0 := S0) (n := n) (F := F)) nonarchimedeanInclusionSp where
  c1 := (Continuous.prodMk_left 1).comp (Continuous.prodMk_left 1)
  c2 := (Continuous.prodMk_right 1).prodMap continuous_id
  comm a b := by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp, Prod.ext_iff]
  surj h := ⟨h.1.1, (h.1.2, h.2), by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp]⟩
  lg := LGrp.prod lgS lgf
  nb J Jo := mem_of_superset ((Jo.preimage (f := fun h : GA F S0 n => (h.1.2, h.2)) (by fun_prop)).mem_nhds J.one_mem)
    fun h hh => ⟨h.1.1, _, hh, by simp [archimedeanInclusionSp, nonarchimedeanInclusionSp]⟩
variable {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
def piS (hσ : IsCusp m σ) : URep (GA F S0 n) := hsURep hσ m.fd fun _ => ΓG_inter
def iS (hσ : IsCusp m σ) : σ →ₗ[ℂ] (piS hσ).E := jH hσ.1
theorem iS_inj (hσ : IsCusp m σ) : Function.Injective (iS hσ) := hilbertEmbedding_injective hσ.1 m.fd
theorem cuspEmbedding_rightTranslate (hσ : IsCusp m σ) (g φ) : (piS hσ).ρ g (iS hσ φ) = iS hσ (rtL hσ.1 g φ) := π0_j hσ.1 m.fd g φ
theorem ev_S (hσ : IsCusp m σ) {α : GA F S0 n → ℂ} (hα : Continuous α) (hs : HasCompactSupport α) (x : (piS hσ).E) :
    ∃ φ : σ, iS hσ φ = ∫ g, α g • (piS hσ).ρ g x ∂m.μ ∧ ∀ φ', iS hσ φ' = x → φ.1 = WhittakerL2Bounds.conv m.μ id α φ'.1 := by
  obtain ⟨h, e⟩ := ev_mem hσ.1 m.fd (fun _ => ΓG_inter) hα hs x
  refine ⟨_, e, fun φ' e' => funext fun g => ?_⟩
  rw [← ev_j hσ.1 m.fd (fun _ => ΓG_inter) hα hs]
  exact congrArg _ e'.symm
theorem compactApproximateIdentity₂ (hn : 1 ≤ n) (hσ : IsCusp m σ) : CompactApproximateIdentity (ur (piS hσ)) m.μ :=
  compactApproximateIdentity_of_smoother hσ.1 m.fd (fun _ => ΓG_inter) (inVol hn m) (smG m hn (inS0 F S0 n))
attribute [irreducible] piS iS
theorem exists_testFunction_fixing_kFinite_smooth (hn : 1 ≤ n) (hσ : IsCusp m σ) {x : (piS hσ).E} (hK : IsKFiniteVector₂ (ur (piS hσ)) (archimedeanInclusionSp '' ArchimedeanMaximalCompactSp F n) x)
    (sm : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : ∃ α, IsJointlySmoothTestFunction α ∧ Continuous α ∧ ∫ g, α g • (piS hσ).ρ g x ∂m.μ = x := by
  have ec : Continuous fun (g : ArchimedeanSymplecticGroup F n) w i j => (g w).val i j :=
    continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => (continuous_symplectic_entry i j).comp (continuous_apply w)
  obtain ⟨a, a1, a2, a3⟩ := fix_abs flI (piS hσ) (compactApproximateIdentity₂ hn hσ) ec (fixed_symplectic_real_pi _ n) Measure.haar hK sm
  have ac := a1.continuous.comp ec
  obtain ⟨J, Jo, Jc, hJ⟩ := flI.lg _ sm
  obtain ⟨c, c0, hc⟩ := int3 (ur (piS hσ)) m.μ Measure.haar Jo Jc (x := x) hJ
  refine ⟨fun g => (c⁻¹ * a fun w i j => (g.1.1 w).val i j) * (J : Set _).indicator 1 (g.1.2, g.2),
    ⟨HasCompactSupport.intro ((a2.prod (Jc.image continuous_fst)).prod (Jc.image continuous_snd)) fun g hg => ?_,
      fun y => c⁻¹ * a y, J, contDiff_const.mul a1, Jo, Jc, fun _ => rfl⟩, ?_, ?_⟩
  · by_contra h
    have h2 := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h)
    exact hg ⟨⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul h)), _, h2, rfl⟩, _, h2, rfl⟩
  · exact (continuous_const.mul (ac.comp (continuous_fst.comp continuous_fst))).mul
      ((IsClopen.continuous_indicator ⟨Jc.isClosed, Jo⟩ continuous_const).comp (by fun_prop))
  refine (hc fun g => c⁻¹ * a fun w i j => (g w).val i j).trans ?_
  simp only [mul_smul, integral_smul]
  rw [smul_inv_smul₀ c0]; exact a3
theorem smooth_of (hn : 1 ≤ n) (hσ : IsCusp m σ) {x : (piS hσ).E} (hK : IsKFiniteVector₂ (ur (piS hσ)) (archimedeanInclusionSp '' ArchimedeanMaximalCompactSp F n) x)
    (sm : x ∈ OpenFixedVectors (ur (piS hσ)) nonarchimedeanInclusionSp) : ∃ φ : σ, iS hσ φ = x ∧ ∃ α, IsJointlySmoothTestFunction α ∧ φ.1 = WhittakerL2Bounds.conv m.μ id α φ.1 := by
  obtain ⟨α, a1, a2, a3⟩ := exists_testFunction_fixing_kFinite_smooth hn hσ hK sm
  obtain ⟨φ, e, h⟩ := ev_S hσ a2 a1.1 x
  exact ⟨φ, e.trans a3, α, a1, h φ (e.trans a3)⟩
end GlobalFlathSymplectic
end LocalHarmonicAnalysis
end
end
section
open NumberField IsDedekindDomain
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open AdelicSymplecticBasics EisensteinContinuation.N
open ContinuousLinearMap (adjoint)
namespace GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable (S0 n) in
def GG : InfinitePlace F ⊕ S0 → Type
  | .inl _ => Sp n ℝ
  | .inr v => Sp n (Fv F v.1)
instance : ∀ i, Group (GG (F := F) S0 n i)
  | .inl _ => inferInstanceAs (Group (Sp n ℝ))
  | .inr v => inferInstanceAs (Group (Sp n (Fv F v.1)))
instance : ∀ i, TopologicalSpace (GG (F := F) S0 n i)
  | .inl _ => inferInstanceAs (TopologicalSpace (Sp n ℝ))
  | .inr v => inferInstanceAs (TopologicalSpace (Sp n (Fv F v.1)))
variable {m : SymplecticMeasureData F S0 n} [m.μ.IsHaarMeasure] [m.μ.IsMulRightInvariant] {σ : Submodule ℂ (GA F S0 n → ℂ)}
def rep (hσ : IsCusp m σ) : (piS hσ).E →ₗ[ℂ] σ :=
  ((iS hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj hσ))).choose
theorem rep_j (hσ : IsCusp m σ) (φ) : rep hσ (iS hσ φ) = φ := DFunLike.congr_fun
  ((iS hσ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (iS_inj hσ))).choose_spec φ
attribute [irreducible] rep
def KFiniteSubmodule {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) (K : Set H) : Submodule ℂ π.E where
  carrier := {x | IsKFiniteVector₂ π K x}
  zero_mem' := Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 (by rintro _ ⟨k, -, rfl⟩; simp))
  add_mem' := fun {u u'} h h' => by
    have : FiniteDimensional ℂ _ := h
    have : FiniteDimensional ℂ _ := h'
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => π.ρ k u) '' K) ⊔
      Submodule.span ℂ ((fun k => π.ρ k u') '' K)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    simp only [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
  smul_mem' := fun c x h => by
    have : FiniteDimensional ℂ _ := h
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => π.ρ k x) '' K)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    simp only [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, hk, rfl⟩)
variable {E : URep (SAdicSymplecticGroup F S0 n)}
theorem translate_mem_range_cuspEmbedding (hσ : IsCusp m σ) (g) : ∀ x ∈ LinearMap.range (iS hσ), (piS hσ).ρ g x ∈ LinearMap.range (iS hσ) := by
  rintro _ ⟨φ, rfl⟩; exact ⟨_, (cuspEmbedding_rightTranslate hσ g φ).symm⟩
end GlobalFlathSymplectic
open GlobalFlathSymplectic
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
end LocalHarmonicAnalysis
end
end
