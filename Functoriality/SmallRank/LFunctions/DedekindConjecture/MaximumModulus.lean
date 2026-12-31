import Mathlib
import Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Functoriality.SmallRank.LFunctions.ArtinConjecture.FormalEulerProduct
import Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
import Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open ArtinSatoTate.FormalEulerProduct (ph gw ph_ne_zero_and_count_normalizedFactors primeIdealProd_injective exists_primeIdealProd_eq hI hI_summable zeta_eq idealTerm_primeIdealProd hasSum_S)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def Good (T : Finset (Pl K)) (𝔞 : Ideal (𝓞 K)) : Prop := 𝔞 ≠ ⊥ ∧ ∀ w ∈ T, ¬ 𝔞 ≤ w.asIdeal

theorem finite_places_above₄ (S : Finset (Pl F)) :
    {w : Pl K | ∃ v ∈ S, w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) = v.asIdeal}.Finite := by
  have hP : (∏ v ∈ S, v.asIdeal) ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ => v.ne_bot
  have hI : Ideal.map (algebraMap (𝓞 F) (𝓞 K)) (∏ v ∈ S, v.asIdeal) ≠ 0 := fun h =>
    hP ((Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K))).1 h)
  refine (Ideal.finite_factors hI).subset ?_
  rintro w ⟨v, hv, e⟩
  refine Ideal.dvd_iff_le.2 (Ideal.map_le_iff_le_comap.2 ?_)
  rw [e]
  exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv)

def TS (K : Type) [Field K] [NumberField K] [Algebra F K] (S : Finset (Pl F)) : Finset (Pl K) := (finite_places_above₄ S).toFinset

end DedekindConjecture.goods
end
end
section
open NumberField Matrix MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.caps
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr
open SymplecticTransfer (rt)
variable {n : ℕ} {H : Type} [Group H]
def Z0 (u : G ℝ n → ℂ) : Prop := (Continuous fun k : MaximalCompactGL ℝ n => u k.1) ∧ ∫ k : MaximalCompactGL ℝ n, u k.1 ∂hm _ = 0
theorem cI {u : MaximalCompactGL ℝ n → ℂ} (h : Continuous u) : Integrable u (hm _) :=
  h.integrable_of_hasCompactSupport (.of_compactSpace _)
def ZeroIntegralSubmodule (n : ℕ) : Submodule ℂ (G ℝ n → ℂ) where
  carrier := {u | Z0 u}
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, by
    simp only [Pi.add_apply]; rw [integral_add (cI ha.1) (cI hb.1), ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' := fun c a ha => ⟨ha.1.const_smul c, by
    simp only [Pi.smul_apply, smul_eq_mul]; rw [integral_const_mul, ha.2, mul_zero]⟩
def TranslatesZeroIntegralSubmodule (j : G ℝ n →* H) : Submodule ℂ (H → ℂ) := ⨅ g, (ZeroIntegralSubmodule n).comap (LinearMap.funLeft ℂ ℂ fun x => g * j x)
theorem mem_translatesZeroIntegralSubmodule {j : G ℝ n →* H} {φ : H → ℂ} : φ ∈ TranslatesZeroIntegralSubmodule j ↔ ∀ g, Z0 fun x => φ (g * j x) := by
  simp only [TranslatesZeroIntegralSubmodule, Submodule.mem_iInf]; rfl
theorem rot_K {a b : Fin n} (ne : a ≠ b) {θ : ℝ} {r : G ℝ n} (hr : IsRot a b θ r) : r ∈ MaximalCompactGL ℝ n := mem_unitaryMaximalCompact.2 (by
  have e : r.valᴴ = rot a b (-θ) := by
    rw [rot_val ne hr]
    simp only [rot, Real.cos_neg, Real.sin_neg, conjTranspose_eq_transpose_of_trivial, transpose_add, transpose_smul,
      transpose_sub, transpose_one, transpose_single]
    module
  rw [e, rot_val ne hr, rot_mul ne, neg_add_cancel, rot_zero])
theorem r_cont {a b : Fin n} (hab : a ≠ b) {r : ℝ → G ℝ n} (hr : ∀ θ, IsRot a b θ (r θ)) : Continuous r := by
  refine LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuous_iff.2 ?_
  have : (Units.val ∘ r) = fun θ => rot a b θ := funext fun θ => rot_val hab (hr θ)
  rw [this]
  unfold rot
  fun_prop
theorem avg_left (f : G ℝ n → ℂ) {k} (hk : k ∈ MaximalCompactGL ℝ n) :
    ∫ x : MaximalCompactGL ℝ n, f (k * x.1) ∂hm _ = ∫ x : MaximalCompactGL ℝ n, f x.1 ∂hm _ :=
  integral_mul_left_eq_self (μ := hm (MaximalCompactGL ℝ n)) (fun x => f x.1) ⟨k, hk⟩
theorem avg_one {f : G ℝ n → ℂ} (cf : Continuous f) {a b : Fin n} (ne : a ≠ b) {m} (h : Four a b m f) :
    ∫ x : MaximalCompactGL ℝ n, f x.1 ∂hm _ = 0 := by
  choose r hr using AutomorphicRepresentationsGL.BadulescuRenardClassification.ex_rot ne
  have c : Continuous fun p : ℝ × MaximalCompactGL ℝ n => f (r p.1 * p.2.1) :=
    cf.comp (((r_cont ne hr).comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))
  have p : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨B, hB⟩ := (isCompact_univ (X := MaximalCompactGL ℝ n)).exists_bound_of_continuousOn (cf.comp continuous_subtype_val).continuousOn
  have i : Integrable (Function.uncurry fun (θ : ℝ) (x : MaximalCompactGL ℝ n) => f (r θ * x.1))
      ((volume.restrict (Set.Ioc 0 (2 * Real.pi))).prod (hm _)) :=
    Integrable.of_bound c.aestronglyMeasurable B (.of_forall fun q => hB ⟨_, mul_mem (rot_K ne (hr q.1)) q.2.2⟩ trivial)
  have e := integral_integral_swap i
  have z : ∀ x : MaximalCompactGL ℝ n, ∫ θ in Set.Ioc 0 (2 * Real.pi), f (r θ * x.1) = 0 := fun x => by
    have := h r hr 0 x.1 (by simp)
    rw [intervalIntegral.integral_of_le p] at this
    simpa using this
  simp only [z, fun θ => avg_left f (rot_K ne (hr θ)), integral_zero, integral_const, smul_eq_zero] at e
  refine e.resolve_left ?_
  simp [Real.pi_pos.le]
theorem mem_ZA_of_mem_prin_of_four {χ} {f : G ℝ n → ℂ} (hf : f ∈ principalSeriesKFinite χ) {a b : Fin n} (ne : a ≠ b) {m} (h : Four a b m f) :
    f ∈ TranslatesZeroIntegralSubmodule (MonoidHom.id _) := mem_translatesZeroIntegralSubmodule.2 fun g => by
  have cf := RamanujanSelberg.GLIntegrationByParts.sc hf.1
  refine ⟨cf.comp (continuous_const.mul continuous_subtype_val), ?_⟩
  obtain ⟨b, k, hk, hb, rfl⟩ := AutomorphicRepresentationsGL.BadulescuRenardClassification.iwasawa_decomposition₂ g
  simp only [MonoidHom.id_apply, mul_assoc, hf.2.2 b _ hb]
  rw [integral_const_mul, avg_left f hk, avg_one cf ne h, mul_zero]
theorem avg_std {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} {ε} (hc : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
    {i c x} (hi : a i = (.inr c, x)) : realStandardModule β a ε ≤ TranslatesZeroIntegralSubmodule (MonoidHom.id _) := by
  have h2 : 1 < Fintype.card (β.B i) := by rw [hc, hi]; simp [SymmetricPowerDeduction.RI.dim]
  obtain ⟨p, q, pq⟩ : ∃ p q : β.B i, p.1 < q.1 := by
    obtain ⟨p, q, pq⟩ := Fintype.one_lt_card_iff.1 h2
    rcases lt_or_gt_of_ne (Subtype.val_injective.ne pq) with h | h
    exacts [⟨p, q, h⟩, ⟨q, p, h⟩]
  refine Submodule.span_le.2 fun f hf => mem_ZA_of_mem_prin_of_four hf.1 pq.ne (m := (c.1 : ℕ)) ?_
  exact hf.2 p.1 q.1 c x pq (p.2.trans q.2.symm) (by rw [p.2, hi])
theorem avg_T {j : G ℝ n →* H} {P V T} (hP : IsGK P) (hT : IsGKModuleMap j P V T) {f} (hf : f ∈ P)
    (h0 : f ∈ TranslatesZeroIntegralSubmodule (MonoidHom.id _)) : T f ∈ TranslatesZeroIntegralSubmodule j := mem_translatesZeroIntegralSubmodule.2 fun g => by
  let W := Submodule.span ℂ ((fun k => rt k f) '' (UnitaryMaximalCompact ℝ (Fin n)))
  have : FiniteDimensional ℂ W := (hP f hf).2.1
  let v : MaximalCompactGL ℝ n → W := fun k => ⟨rt k.1 f, Submodule.subset_span ⟨k.1, k.2, rfl⟩⟩
  let L : G ℝ n → W →ₗ[ℂ] ℂ := fun x => LinearMap.proj x ∘ₗ W.subtype
  have key : ∀ l ∈ Submodule.span ℂ (Set.range L), (Continuous fun k => l (v k)) ∧ ∫ k, l (v k) ∂hm _ = 0 := fun l hl => by
    induction hl using Submodule.span_induction with
    | mem l h => obtain ⟨x, rfl⟩ := h; exact mem_translatesZeroIntegralSubmodule.1 h0 x
    | zero => exact ⟨continuous_const, by simp⟩
    | add a b _ _ ha hb => exact ⟨ha.1.add hb.1, by
        simp only [LinearMap.add_apply]; rw [integral_add (cI ha.1) (cI hb.1), ha.2, hb.2, add_zero]⟩
    | smul c a _ ha => exact ⟨ha.1.const_smul c, by
        simp only [LinearMap.smul_apply, smul_eq_mul]; rw [integral_const_mul, ha.2, mul_zero]⟩
  have := key (LinearMap.proj g ∘ₗ T ∘ₗ W.subtype) (FiniteDimensional.mem_span_of_iInf_ker_le_ker fun y hy => by
    have : y = 0 := Subtype.ext (funext fun x => (Submodule.mem_iInf _).1 hy x)
    rw [this]; exact zero_mem _)
  have e : ∀ k, (LinearMap.proj g ∘ₗ T ∘ₗ W.subtype : W →ₗ[ℂ] ℂ) (v k) = T f (g * j k.1) := fun k =>
    congrFun ((hT f hf).2.1 k.1 k.2) g
  simpa only [e, Z0] using this
end DedekindConjecture.caps
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr DedekindConjecture.caps in
theorem DedekindConjecture.caps.sph : DedekindConjecture.SphericalImaginaryInfinitesimalChar := by
  intro K _ _ n π w h0 ⟨ψ, hψ, ne, fx⟩ z hz
  simp only [DedekindConjecture.lamR, pz, restrictRealParameterToComplex, Multiset.mem_map, Multiset.mem_bind] at hz
  obtain ⟨_, ⟨⟨c | c, x⟩, ha, hb⟩, rfl⟩ := hz
  · obtain rfl : x = 0 := h0 _ ha
    obtain rfl := Multiset.mem_singleton.1 hb
    simp
  · refine absurd (funext fun g => ?_) ne
    have m : ψ ∈ TranslatesZeroIntegralSubmodule (jR w) := Submodule.span_le.2 (by
      rintro _ ⟨β, a, ε, T, hc, hp, gk, hT, f, hf, rfl⟩
      rw [hp] at ha
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ha
      exact avg_T gk hT hf (avg_std hc hi hf)) ((RamanujanSelberg.stdS K n π).1 w hψ)
    have z := (mem_translatesZeroIntegralSubmodule.1 m g).2
    have e : ∀ k : MaximalCompactGL ℝ n, ψ (g * jR w k.1) = ψ g := fun k => congrFun (fx k.1 k.2) g
    have := LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm (MaximalCompactGL ℝ n)
    simpa [e] using z
end
end
section
open NumberField Matrix MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture.caps
open RamanujanSelberg RamanujanSelberg.SquareIntegrableTranslateSpan
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open SymplecticTransfer (rt)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {μ : Measure (G1 K (Fin n))} {D : Set (G1 K (Fin n))}
  {W : Submodule ℂ (GK K n → ℂ)} {s : ℂ} {τ : (GK K n → ℂ) →ₗ[ℂ] Lp ℂ 2 (nu μ D)} [μ.IsHaarMeasure]
  {Z : Type} [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
variable (μ D s) in
def WW : Submodule ℂ (GK K n → ℂ) := ⨅ x, (Gd μ D s).comap (SymplecticTransfer.rtL x)
end DedekindConjecture.caps
end
end
