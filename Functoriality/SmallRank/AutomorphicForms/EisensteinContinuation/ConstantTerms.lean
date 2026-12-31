import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CanonicalLifts
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UniquenessOfSolutions
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Convolution
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnfolding
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FiniteDimensionality
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspFormProjection
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.DualWhittakerModels
import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.SymplecticIsomorphism
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Main
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.FredholmFiniteness
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.MetaplecticBasic
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.UnipotentOrbits
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.ReductionTheory
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.GenuineBumpFunction
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.RapidDecay
import Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.KernelDifferences
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem eps_inv (hε : IsEps C M ε) {g : AdelicMetaplecticGroup C M} (hg : prH C M g ∈ ΓG S0 n) : ε g⁻¹ = ε g ∧ ε 1 = 1 := by
  have h1 : ε 1 = 1 := eps_Z hε (e := 1) ⟨metaplecticProjection_one, by simp⟩
  have := eps_mul hε hg (γ' := g⁻¹) (by rw [metaplecticProjection_inv]; exact inv_mem hg)
  rw [mul_inv_cancel, h1] at this
  exact ⟨by linear_combination (-ε g⁻¹) * eps_sq hε hg - ε g * this, h1⟩
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
open scoped ENNReal NNReal
theorem exp_log (t : ℝ) (g : GA F S0 n) : Real.exp (t * Real.log (AdelicIwasawaHeight g)) = AdelicIwasawaHeight g ^ t := by
  rw [Real.rpow_def_of_pos (adelicHeight_pos _), mul_comm]
end EisensteinContinuation.C
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace EisensteinContinuation.C
open SymplecticTransfer AdelicSymplecticBasics AdelicThetaCover EisensteinContinuation.D
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {M : Mps ψ n} {C : SemilocalMetaplecticCovers ψ n}
  {m : SymplecticMeasureData F S0 n} {l : LeviMeasureData F S0 n} {ε : AdelicMetaplecticGroup C M → ℂ} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} {f : AdelicMetaplecticGroup C M → ℂ}
theorem exists_isCompact_superset_preimage_mS {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] {K : Set (Sp n A)}
    (hK : IsCompact K) : ∃ K' : Set (GL (Fin n) A), IsCompact K' ∧ ∀ a, mS a ∈ K → a ∈ K' := by
  have c1 : Continuous fun g : Sp n A => g.val.toBlocks₁₁ :=
    continuous_matrix fun i j => continuous_symplectic_entry _ _
  have c2 : Continuous fun g : Sp n A => g.val.toBlocks₂₂ᵀ :=
    continuous_matrix fun i j => continuous_symplectic_entry _ _
  exact ⟨_, gl_closedEmb.isCompact_preimage ((hK.image c1).prod (hK.image c2)),
    fun a ha => ⟨⟨_, ha, by simp [siegelLevi_val]⟩, ⟨_, ha, by simp [siegelLevi_val]⟩⟩⟩
theorem KL_cpt : CompactSpace (LeviMaximalCompact (F := F) S0 n) := by
  obtain ⟨K1, a1, a2⟩ := exists_isCompact_superset_preimage_mS ((E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)).image
    (E5.toR.symm.continuous.comp continuous_fst))
  obtain ⟨K2, b1, b2⟩ := exists_isCompact_superset_preimage_mS ((E4.isCompact_adelicMaximalCompact (S0 := S0) (n := n)).image continuous_snd)
  refine isCompact_iff_compactSpace.1 ((isClosed_normOneAdelicGL.isClosedEmbedding_subtypeVal.isCompact_preimage
    (a1.prod b1)).of_isClosed_subset (E4.isCompact_adelicMaximalCompact.isClosed.preimage (E4.continuous_adelicSiegelLevi.comp continuous_subtype_val))
      fun a ha => ⟨a2 _ ⟨_, ha, ?_⟩, b2 _ ⟨_, ha, rfl⟩⟩)
  exact E5.toR.symm_apply_eq.2 (E5.symplecticSemilocalEquiv_siegelLevi a.1.1 a.1.2).symm
theorem D_props {Φ} (h : Φ ∈ 𝒟 l f) : Φ ∈ 𝒢 f ∧ E4.IsSiegelUnipotentInvariant Φ ∧ ∀ x, metaplecticLeviRestriction Φ x ∈ C2L l ∧ Rapid (metaplecticLeviRestriction Φ x) := by
  refine Submodule.span_induction (fun Φ h => h) ?_ ?_ ?_ h
  · have : ∀ x, metaplecticLeviRestriction (0 : AdelicMetaplecticGroup C M → ℂ) x = 0 := fun x => funext fun _ => mul_zero _
    exact ⟨zero_mem _, fun _ _ _ => rfl, fun x => this x ▸ ⟨⟨continuous_const, fun _ _ _ => rfl, MemLp.zero,
      fun _ _ _ _ _ _ => by simp⟩, fun r => ⟨0, by simp⟩⟩⟩
  · rintro a b - - ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨add_mem a1 b1, fun u hu x => by simp [a2 u hu x, b2 u hu x], fun x => ?_⟩
    rw [metaplecticLeviRestriction_add]
    refine ⟨by simpa using AbstractUnfolding.C2_sub (a3 x).1 (C2_smul (b3 x).1 (-1)), fun r => ?_⟩
    obtain ⟨A, hA⟩ := (a3 x).2 r
    obtain ⟨B, hB⟩ := (b3 x).2 r
    exact ⟨A + B, fun t => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (hA t) (hB t))⟩
  · rintro c a - ⟨a1, a2, a3⟩
    refine ⟨Submodule.smul_mem _ c a1, fun u hu x => by simp [a2 u hu x], fun x => ?_⟩
    rw [metaplecticLeviRestriction_smul]
    exact ⟨C2_smul (a3 x).1 c, (a3 x).2.smul c⟩
variable [NeZero n]
theorem Psi_ex {Φ : AdelicMetaplecticGroup C M → ℂ} (hg : E4.Gen Φ) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) (x) :
    ex (metaplecticLeviRestriction Φ x) = E4.Psi Φ x := funext fun a => by
  have z : ∀ t y, E4.Psi Φ y (E2.zA S0 n t) = E4.Psi Φ y 1 := fun t y => by
    have : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card (Fin n) := by positivity
    have e := h5 (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n))) (mH C M 1 * y)
    rw [splitCentreElement, mul_div_cancel_right₀ _ this.ne', mul_assoc, inv_mul_cancel_left] at e
    rw [E4.Psi, E4.Psi, e, γH_z, E4.ad_one, E4.ad, E2.absDet_splitCenter, ← Real.exp_mul, mul_comm _ t, mul_comm _ (E4.rh n)]
    have := γH_ne (C := C) (M := M) 1
    have := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero
      (E4.rh n * (t * (Fintype.card (InfinitePlace F) * Fintype.card (Fin n)))))
    field_simp
  have e := z (-E2.tA a) (mH C M a * x)
  rw [E4.Psi_leviLift_mul hg h3] at e
  rw [res_Psi, ex, E2.normOneProjection_val]
  simpa [rt, γH_ne, E4.ad_ne] using e
theorem leviRestriction_levi_mul {Φ : AdelicMetaplecticGroup C M → ℂ} (hg : E4.Gen Φ) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) (a x) :
    metaplecticLeviRestriction Φ (mH C M a * x) = (γH C M a * E4.ad (E4.rh n) a) • rt (pj a) (metaplecticLeviRestriction Φ x) := funext fun b => by
  rw [res_Psi, E4.Psi_leviLift_mul hg h3, ← Psi_ex hg h3 h5, ← E2.extend_rightTranslate_normOneProjection]
  simp [E2.ex_coe]
theorem build {du} (hf : Sec C M ρ du f) {σ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)} (hσ : ∀ φ ∈ σ, Continuous φ)
    {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒢 f) (h3 : E4.IsSiegelUnipotentInvariant Φ)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x)
    (G : Submodule ℂ ((NormOneAdelicGL F S0 n → ℂ) × (NormOneAdelicGL F S0 n → ℂ))) (g0 : ∀ u, (0, u) ∈ G → u = 0)
    (gr : ∀ c u a, (c, u) ∈ G → (rt a c, rt a u) ∈ G) (gs : ∀ c u, (c, u) ∈ G → u ∈ σ)
    (ex' : ∀ k : MetaplecticMaximalCompact C M, ∃ u, (metaplecticLeviRestriction Φ k.1, u) ∈ G) : ∃ w ∈ 𝒲 σ f false, ∀ x, (metaplecticLeviRestriction Φ x, metaplecticLeviRestriction w x) ∈ G := by
  have hg := E4.GenFn.gen hΦ.1
  have rn : ∀ v ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, metaplecticLeviRestriction Φ (nH C M v * x) = metaplecticLeviRestriction Φ x := fun v hv x => by
    rw [res_Psi, res_Psi, E4.Psi_unipotentLift_mul hg h3 hv]
  have all : ∀ x, ∃ u, (metaplecticLeviRestriction Φ x, u) ∈ G := fun x => by
    obtain ⟨a, v, hv, k, hk, rfl⟩ := cover_iwasawa_decomposition x
    obtain ⟨u, hu⟩ := ex' ⟨k, hk⟩
    rw [mul_assoc, leviRestriction_levi_mul hg h3 h5, rn v hv]
    exact ⟨_, G.smul_mem _ (gr _ _ _ hu)⟩
  choose u hu using all
  have uq : ∀ x v, (metaplecticLeviRestriction Φ x, v) ∈ G → u x = v := fun x v hv =>
    sub_eq_zero.1 (g0 _ (by simpa using G.sub_mem (hu x) hv))
  have lin : ∀ {ι : Type} (s : Finset ι) (c : ι → ℂ) (y : ι → AdelicMetaplecticGroup C M) x,
      metaplecticLeviRestriction Φ x = ∑ i ∈ s, c i • metaplecticLeviRestriction Φ (y i) → u x = ∑ i ∈ s, c i • u (y i) := fun s c y x e => uq _ _ (by
    have := G.sum_mem (t := s) fun i _ => G.smul_mem (c i) (hu (y i))
    convert this using 1
    exact Prod.ext (by simpa [Prod.fst_sum] using e) (by simp [Prod.snd_sum]))
  have um : ∀ a x, u (mH C M a * x) = (γH C M a * E4.ad (E4.rh n) a) • rt (pj a) (u x) := fun a x =>
    uq _ _ (by rw [leviRestriction_levi_mul hg h3 h5]; exact G.smul_mem _ (gr _ _ _ (hu x)))
  set w : AdelicMetaplecticGroup C M → ℂ := fun x => u x 1 with hw
  have wm : ∀ a x, w (mH C M a * x) = γH C M a * E4.ad (E4.rh n) a * ex (u x) a := fun a x => by
    simp [hw, um, rt, ex]
  have wP : ∀ x, E4.Psi w x = ex (u x) := fun x => funext fun a => by
    rw [E4.Psi, wm, inv_mul_cancel_left₀ (mul_ne_zero (γH_ne _) (E4.ad_ne _ _))]
  have wr : ∀ x, metaplecticLeviRestriction w x = u x := fun x => by
    rw [res_Psi, wP]; exact funext fun a => E2.ex_coe _ _
  have wg : E4.Gen w := fun z x hz => by
    have : u (z * x) = (E4.eR z.1 * E4.eF z.2) • u x := uq _ _ (by
      rw [res_Psi, E4.Psi_gen hg z x hz]
      have := G.smul_mem (E4.eR z.1 * E4.eF z.2) (hu x)
      rwa [res_Psi] at this)
    simp [hw, this]
  have wn : E4.IsSiegelUnipotentInvariant w := fun v hv x => by
    simp only [hw, uq (nH C M v * x) (u x) (by rw [rn v hv]; exact hu x)]
  have we : IsFixedByIdempotent f w := fun x => by
    classical
    obtain ⟨k, τ, c, h1, h2⟩ := exists_lagrange_interpolation_kType hf
    have : onK w x = ∑ j, ((c j).sum fun k' a => a * w (x * k'.1)) • τ j := funext fun κ => by
      have := lin (Finset.univ.sigma fun j => (c j).support) (fun p => c p.1 p.2 * τ p.1 κ)
        (fun p => x * p.2.1) (x * κ.1) (funext fun a => by
          have := congrFun (h2 _ (hΦ.2 (mH C M a.1 * x))) κ
          simp only [onK, mul_assoc] at this
          simp only [metaplecticLeviRestriction, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
            Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
      simp only [onK, hw, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sigma, Finsupp.sum,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h1 j)
  have wc : ∀ x : AdelicMetaplecticGroup C M, Continuous fun y => w (x * ((y, 1), 1)) := by
    have := levelThetaFixedPoints_fd hf hΦ.2
    obtain ⟨k, t, c, B, -, hc⟩ := E4.translate_expansion_bounded hΦ.1 (S := E4.CoverMaximalCompact C M) le_rfl
    refine E4.cont_of wg wn (fun x => wP x ▸ E2.ex_cont (hσ _ (gs _ _ (hu x)))) (t := fun j => (t j).1)
      (c := fun j y => (c j).sum fun x a => a * Φ (x * E4.realCoverInclusion y))
      (fun j => continuous_finsetSum _ fun x _ => continuous_const.mul (hΦ.1.2.1 x)) fun κ hκ => funext fun x => ?_
    have := lin Finset.univ (fun j => (c j).sum fun x a => a * Φ (x * E4.realCoverInclusion κ)) (fun j => x * (t j).1)
      (x * E4.realCoverInclusion κ) (funext fun a => by
        have := congrFun (hc _ hκ).1 (mH C M a.1 * x)
        simp only [rt, mul_assoc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
        simp only [metaplecticLeviRestriction, this, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
    simp [rt, hw, this]
  have wG := mem_G hf wg wc we
  exact ⟨w, ⟨E4.sec_iff.2 ⟨wG.1, levelThetaFixedPoints_fd hf we, wn, fun x => ⟨u x, gs _ _ (hu x), (wP x).symm⟩⟩, we⟩,
    fun x => wr x ▸ hu x⟩
abbrev LeviQuotientFunctionSpace (l : LeviMeasureData F S0 n) := ContinuousInvariantL2 ((ΓL F S0 _).subgroupOf (G1 F S0 (Fin n))) l.m.μ l.m.D
def Gr (l : LeviMeasureData F S0 n) [l.m.μ.IsMulRightInvariant] (σ σ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (h : σ ⊔ σ' ≤ LeviQuotientFunctionSpace l) :
    Submodule ℂ ((NormOneAdelicGL F S0 n → ℂ) × (NormOneAdelicGL F S0 n → ℂ)) where
  carrier := {p | p.1 ∈ LeviQuotientFunctionSpace l ∧ p.2 ∈ σ ∧ ∃ u' ∈ σ', ∀ χ ∈ σ ⊔ σ', innerProductOn l.m.μ l.m.D (p.1 - (p.2 + u')) χ = 0}
  zero_mem' := ⟨zero_mem _, zero_mem _, 0, zero_mem _, fun χ _ => by simp [innerProductOn]⟩
  add_mem' := by
    rintro a b ⟨a1, a2, u, a3, a4⟩ ⟨b1, b2, v, b3, b4⟩
    have := l.m.haar
    refine ⟨add_mem a1 b1, add_mem a2 b2, u + v, add_mem a3 b3, fun χ hχ => ?_⟩
    have := innerProductOn_add_left (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))).2.2
      (sub_mem b1 (h (Submodule.add_mem_sup b2 b3))).2.2 (h hχ).2.2
    rw [a4 χ hχ, b4 χ hχ, add_zero] at this
    rw [← this]; congr 1; simp only [Prod.fst_add, Prod.snd_add]; abel
  smul_mem' := by
    rintro c a ⟨a1, a2, u, a3, a4⟩
    have := l.m.haar
    refine ⟨Submodule.smul_mem _ c a1, Submodule.smul_mem _ c a2, c • u, Submodule.smul_mem _ c a3, fun χ hχ => ?_⟩
    have := innerProductOn_smul_left (μ := l.m.μ) (D := l.m.D) c (a.1 - (a.2 + u)) χ
    rw [a4 χ hχ, mul_zero] at this
    rw [← this]; congr 1; simp [smul_sub]
theorem build_Gr [l.m.μ.IsMulRightInvariant] {du} (hf : Sec C M ρ du f) {σ σ' : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
    (h : σ ⊔ σ' ≤ LeviQuotientFunctionSpace l) (r : IsRightInvariantSpace σ) (r' : IsRightInvariantSpace σ') (hd : σ ⊓ σ' = ⊥) {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒢 f)
    (h3 : E4.IsSiegelUnipotentInvariant Φ) (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x)
    (hc : ∀ x, metaplecticLeviRestriction Φ x ∈ LeviQuotientFunctionSpace l)
    (pr : ∀ k : MetaplecticMaximalCompact C M, ∃ u ∈ σ ⊔ σ', ∀ χ ∈ σ ⊔ σ', innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ k.1 - u) χ = 0) :
    (∀ u, (0, u) ∈ Gr l σ σ' h → u = 0) ∧ ∃ w ∈ 𝒲 σ f false, ∀ x, (metaplecticLeviRestriction Φ x, metaplecticLeviRestriction w x) ∈ Gr l σ σ' h := by
  have := l.m.haar
  have g0 : ∀ u, (0, u) ∈ Gr l σ σ' h → u = 0 := by
    rintro u ⟨-, a2, v, a3, a4⟩
    have m := neg_mem (Submodule.add_mem_sup a2 a3)
    have := eq_zero_of_innerProductOn_self_eq_zero l.m.fd (h m) (by simpa using a4 _ m)
    have e : u = -v := eq_neg_of_add_eq_zero_left (neg_eq_zero.1 this)
    have : u ∈ σ ⊓ σ' := ⟨a2, e ▸ neg_mem a3⟩
    simpa [hd] using this
  refine ⟨g0, build hf (fun φ hφ => (h (Submodule.mem_sup_left hφ)).1) hΦ h3 h5 _ g0 ?_ (fun c u a => a.2.1)
    fun k => ?_⟩
  · rintro c u a ⟨a1, a2, v, a3, a4⟩
    refine ⟨rightTranslation_mem_continuousL2 l.m.fd a1 a, r a _ a2, rt a v, r' a _ a3, fun χ hχ => ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hχ
    have m := Submodule.add_mem_sup (r a⁻¹ _ hx) (r' a⁻¹ _ hy)
    have := innerProductOn_rightTranslation l.m.fd (sub_mem a1 (h (Submodule.add_mem_sup a2 a3))) (h m) a
    rw [a4 _ m] at this
    rw [← this]; congr 1; funext g; simp [rt]
  · obtain ⟨u, hu, e⟩ := pr k
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hu
    exact ⟨x, hc _, hx, y, hy, e⟩
theorem proj (hs : InSpecL l) (hA : InAdmL l) (hr : CuspFormsRapidDecay l) (hρ : l.Cusp ρ) {du} (hf : Sec C M ρ du f)
    {Φ : AdelicMetaplecticGroup C M → ℂ} (hΦ : Φ ∈ 𝒟 l f)
    (h5 : ∀ t x, Φ (splitCentreElement C M t * x) = Real.exp (((n : ℝ) + 1) / 2 * t) * Φ x) :
    ∃ w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true, ∀ x, metaplecticLeviRestriction (Φ - w) x ∈ 𝒵 l ρ := by
  have hn : 1 ≤ n := Nat.pos_of_neZero n
  have := l.m.haar
  have := hs.1
  have := KL_cpt (F := F) (S0 := S0) (n := n)
  have := T_fd hf
  have hρ' := E6.star_cusp hρ
  set ρ' := E6.starρ ρ
  obtain ⟨p1, p2, p3⟩ := D_props hΦ
  have le : ρ ⊔ ρ' ≤ LeviQuotientFunctionSpace l := sup_le (fun φ h => mem_continuousL2_of_mem_cuspidal (hρ.1.1 h)) fun φ h => mem_continuousL2_of_mem_cuspidal (hρ'.1.1 h)
  have pr : ∀ k : MetaplecticMaximalCompact C M, ∃ u ∈ ρ ⊔ ρ', ∀ χ ∈ ρ ⊔ ρ', innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ k.1 - u) χ = 0 := fun k => by
    obtain ⟨u, hu, e⟩ := proj_abs l.m.fd (LeviMaximalCompact S0 n) hρ.1 hρ'.1 (by
      rintro σ (rfl | rfl)
      exacts [hA _ hρ, hA _ hρ']) (mem_continuousL2_of_mem_cuspidal (p3 k.1).1) _ (res_type (E4.GenFn.gen p1.1) p2 p1.2 k)
    exact ⟨u, hu, fun χ hχ => by rw [innerProductOn_conj_symm, e χ hχ, map_zero]⟩
  have main : ∃ w ∈ 𝒲 ρ f false ⊔ 𝒲 ρ f true, ∀ x, ∀ χ ∈ ρ ⊔ ρ',
      innerProductOn l.m.μ l.m.D (metaplecticLeviRestriction Φ x - metaplecticLeviRestriction w x) χ = 0 := by
    have ci : ClosedInv _ (𝒩L F S0 _) l.m.μ l.m.D (ρ ⊓ ρ') := ⟨fun φ h => hρ.1.1 h.1,
      fun g φ h => ⟨hρ.1.2.1 g φ h.1, hρ'.1.2.1 g φ h.2⟩, fun φ h a =>
        ⟨hρ.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.1, b.2⟩,
          hρ'.1.2.2 φ h fun e he => (a e he).imp fun _ b => ⟨b.1.2, b.2⟩⟩⟩
    rcases hρ.2.2 _ inf_le_left ci with e | e
    · have le' : ρ' ⊔ ρ ≤ LeviQuotientFunctionSpace l := sup_comm ρ ρ' ▸ le
      obtain ⟨-, w1, a1, a2⟩ := build_Gr hf le hρ.1.2.1 hρ'.1.2.1 e p1 p2 h5 (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) pr
      obtain ⟨g0, w2, b1, b2⟩ := build_Gr hf le' hρ'.1.2.1 hρ.1.2.1 (inf_comm ρ ρ' ▸ e) p1 p2 h5
        (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (sup_comm ρ ρ' ▸ pr)
      refine ⟨w1 + w2, Submodule.add_mem_sup a1 (W_true (ρ := ρ) (f := f) hn ▸ b1), fun x => ?_⟩
      obtain ⟨c1, c2, v, c3, c4⟩ := a2 x
      have m : (metaplecticLeviRestriction Φ x, v) ∈ Gr l ρ' ρ le' := ⟨c1, c3, _, c2, fun χ hχ => by
        rw [add_comm]; exact c4 χ (sup_comm ρ' ρ ▸ hχ)⟩
      have : metaplecticLeviRestriction w2 x = v := sub_eq_zero.1 (g0 _ (by simpa using Submodule.sub_mem _ (b2 x) m))
      rw [metaplecticLeviRestriction_add, this]; exact c4
    · have e' : ρ ⊔ ρ' = ρ' ⊔ ⊥ := by rw [sup_bot_eq, sup_eq_right, ← e]; exact inf_le_right
      obtain ⟨-, w2, b1, b2⟩ := build_Gr hf (e' ▸ le) hρ'.1.2.1 (fun g φ h => by
        rw [Submodule.mem_bot] at h ⊢; rw [h]; rfl) (inf_bot_eq _) p1 p2 h5 (fun x => mem_continuousL2_of_mem_cuspidal (p3 x).1) (e' ▸ pr)
      refine ⟨w2, Submodule.mem_sup_right (W_true (ρ := ρ) (f := f) hn ▸ b1), fun x => ?_⟩
      obtain ⟨-, -, v, c3, c4⟩ := b2 x
      rw [(Submodule.mem_bot ℂ).1 c3, add_zero] at c4
      exact e' ▸ c4
  obtain ⟨w, hw, e⟩ := main
  have wD : w ∈ 𝒟 l f := (sup_le (fun _ => W_D hn hr hρ) fun _ => W_D hn hr hρ : _ ≤ 𝒟 l f) hw
  refine ⟨w, hw, fun x => ?_⟩
  obtain ⟨q1, q2⟩ := (D_props (sub_mem hΦ wD)).2.2 x
  have e2 : metaplecticLeviRestriction (Φ - w) x = metaplecticLeviRestriction Φ x - metaplecticLeviRestriction w x := funext fun a => by simp [metaplecticLeviRestriction, mul_sub]
  refine ⟨q1, q2, fun φ hφ du => ?_⟩
  have k : ∀ χ ∈ ρ ⊔ ρ', innerProductOn l.m.μ l.m.D χ (metaplecticLeviRestriction (Φ - w) x) = 0 := fun χ hχ => by
    rw [innerProductOn_conj_symm, e2, e x χ hχ, map_zero]
  cases du
  · simpa [innerProductOn, E2.ex_coe] using k φ (Submodule.mem_sup_left hφ)
  · have := k _ (Submodule.mem_sup_right (E6.starφ_mem hφ))
    simpa [innerProductOn, ← E6.ex_starφ hn, E2.ex_coe] using this
end EisensteinContinuation.C
end
end
