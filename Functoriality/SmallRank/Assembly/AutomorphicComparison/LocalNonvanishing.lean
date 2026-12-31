import Functoriality.SmallRank.Assembly.AutomorphicComparison.IrreducibleSubquotients
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.Assembly.AutomorphicComparison.GlobalStatement
import Mathlib.Combinatorics.Enumerative.Composition
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.Padding
section
open NumberField Matrix
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
section ind
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n : ℕ}
theorem mem_parabolicInducedSpace {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z : Fin β.r → ℂ} {f} :
    f ∈ ParabolicInducedSpace β π z ↔
      f ∈ SymplecticTransfer.Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x h => exact h
  | zero => exact ⟨fs_zero, fun l p g _ => by simp⟩
  | add x y _ _ a b => exact ⟨fs_add a.1 b.1, fun l p g h => by
      simp [a.2 l p g h, b.2 l p g h]⟩
  | smul c x _ a => exact ⟨fs_smul c a.1, fun l p g h => by
      simp [a.2 l p g h, smul_comm c]⟩
theorem rightInvariant_parabolicInducedSpace (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z) : SymplecticTransfer.IsRightInvariantSpace (ParabolicInducedSpace β π z) :=
  fun h f hf => by
    rw [mem_parabolicInducedSpace] at hf ⊢
    exact ⟨smooth_rightTranslate h hf.1, fun l p g e => by simpa [SymplecticTransfer.rt, mul_assoc] using hf.2 l p (g * h) e⟩
theorem smooth_of_mem_parabolicInducedSpace {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) v)} {z} : ∀ f ∈ ParabolicInducedSpace β π z, SymplecticTransfer.FSmooth f :=
  fun _ hf => (mem_parabolicInducedSpace.1 hf).1
theorem pi_eq (𝔣 : SymplecticTransfer.Fam n v) (z) : 𝔣.InducedFamilySpace z = ParabolicInducedSpace 𝔣.β (fun i => squareIntegrableRep (𝔣.δ i)) z := rfl
theorem rightInvariant_inducedFamily (𝔣 : SymplecticTransfer.Fam n v) (z) : SymplecticTransfer.IsRightInvariantSpace (𝔣.InducedFamilySpace z) := pi_eq 𝔣 z ▸ rightInvariant_parabolicInducedSpace _ _ z
theorem smooth_of_mem_inducedFamily (𝔣 : SymplecticTransfer.Fam n v) (z) : ∀ f ∈ 𝔣.InducedFamilySpace z, SymplecticTransfer.FSmooth f :=
  smooth_of_mem_parabolicInducedSpace (β := 𝔣.β) (π := fun i => squareIntegrableRep (𝔣.δ i))
theorem tw_zero {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)) : ρ.tw 0 = ρ := by
  cases ρ
  simp only [Rp.tw]
  congr
  ext g y; simp
theorem sq_good {ι : Type} [Fintype ι] [DecidableEq ι] (δ : SymplecticTransfer.SqInt v ι) : (squareIntegrableRep δ).Good :=
  ⟨δ.smooth, δ.irr⟩
theorem exists_whittaker_map_surjective {ψ : AddChar (AdelicSymplecticBasics.Fv F v) Circle} {𝔣 : SymplecticTransfer.Fam n v} (hJ : SymplecticTransfer.InJac 𝔣 ψ) (z) :
    ∃ S : (GLv (Fin n) v → 𝔣.Y) →ₗ[ℂ] (GLv (Fin n) v → ℂ), (𝔣.InducedFamilySpace z).map S = 𝔣.FamilyWhittakerModel ψ z ∧
      (∀ g f, S (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (S f)) ∧ ∃ f ∈ 𝔣.InducedFamilySpace z, S f ≠ 0 := by
  obtain ⟨Λ, h, -⟩ := hJ
  obtain ⟨h1, ⟨ξ, hξ, h2⟩, h3⟩ := h z
  let S : (GLv (Fin n) v → 𝔣.Y) →ₗ[ℂ] (GLv (Fin n) v → ℂ) :=
    LinearMap.pi fun a => (Λ z).comp (rtR _ _ a)
  have hS : ∀ f a, S f a = Λ z (SymplecticTransfer.rt a f) := fun _ _ => rfl
  refine ⟨S, le_antisymm ?_ (Submodule.span_le.2 ?_), fun g f => ?_, ξ, hξ, fun e => h2 ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact Submodule.subset_span ⟨Λ z, h1, f, hf, rfl⟩
  · rintro _ ⟨Λ', a, f, hf, rfl⟩
    obtain ⟨c, hc⟩ := h3 Λ' a
    refine ⟨c • f, Submodule.smul_mem _ c hf, ?_⟩
    rw [map_smul]; funext a
    rw [hc _ (rightInvariant_inducedFamily _ z a f hf)]; rfl
  · funext a; rw [hS, rightTranslate_rightTranslate₂]; rfl
  · have := congrFun e 1
    rwa [hS, rt_one] at this
end ind
variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ}
theorem unr_sum {l : Loc} {α : Type} [Fintype α] {f : α → l.Par} : Unr (∑ i, f i) ↔ ∀ i, Unr (f i) := by
  simp only [Unr, Multiset.mem_sum]; aesop
end AutomorphicComparison
end
end
section
open Finset Filter
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
theorem sum_sing {α ι : Type} [Fintype ι] (f : ι → α) :
    ∑ i, ({f i} : Multiset α) = univ.val.map f := (Multiset.bind_singleton univ.val f)
theorem exists_blocks {α : Type} {n : ℕ} (φ : Multiset α) (d : α → ℕ) (x : α → ℝ)
    (hd : ∀ a ∈ φ, 0 < d a) (hn : (φ.map d).sum = n) : ∃ (β : SymplecticTransfer.Blocks n) (a : Fin β.r → α),
    φ = ∑ i, {a i} ∧ (∀ i, Fintype.card (β.B i) = d (a i)) ∧ Antitone fun i => x (a i) := by
  classical
  obtain ⟨l, hl, hp⟩ : ∃ l : List α, (l : Multiset α) = φ ∧ l.Pairwise fun a b => x b ≤ x a := by
    refine ⟨φ.toList.mergeSort fun a b => decide (x b ≤ x a), ?_, ?_⟩
    · rw [Multiset.coe_eq_coe.2 (List.mergeSort_perm _ _), Multiset.coe_toList]
    · have := List.pairwise_mergeSort (le := fun a b => decide (x b ≤ x a))
        (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h2.trans h1)
        (fun a b => by simpa using le_total _ _) φ.toList
      simpa using this
  subst hl
  let c : Composition n := ⟨l.map d, fun hi => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hi; exact hd a ha, by simpa using hn⟩
  have hlen : c.length = l.length := by simp [c, Composition.length]
  let a : Fin c.length → α := fun i => l.get (i.cast hlen)
  have hb : ∀ i, c.blocksFun i = d (a i) := fun i => by simp [c, a, Composition.blocksFun]
  have mono : Monotone c.index := fun j j' h => by
    by_contra hc
    have h1 := c.lt_sizeUpTo_index_succ j'
    have h2 := c.sizeUpTo_index_le j
    have h3 : c.sizeUpTo (c.index j').succ ≤ c.sizeUpTo (c.index j) :=
      c.monotone_sizeUpTo (by have := not_le.1 hc; simp only [Fin.val_succ]; omega)
    have : (j : ℕ) ≤ j' := h
    omega
  refine ⟨⟨c.length, c.index, mono, fun i => ⟨_, c.index_embedding i ⟨0, c.one_le_blocksFun i⟩⟩⟩, a, ?_,
    fun i => ?_, fun i j h => ?_⟩
  · have : List.ofFn a = l := by
      apply List.ext_get <;> simp [a, hlen]
    rw [← this, ← Fin.univ_val_map]
    exact (sum_sing a).symm
  · rw [← hb]
    refine (Fintype.card_congr (Equiv.ofBijective (fun j : Fin (c.blocksFun i) =>
      (⟨c.embedding i j, c.index_embedding i j⟩ : {j // c.index j = i})) ⟨fun j j' e => ?_, fun j => ?_⟩)).symm.trans
      (Fintype.card_fin _)
    · exact (c.embedding i).injective (congrArg Subtype.val e)
    · obtain ⟨k, hk⟩ := c.mem_range_embedding_iff'.2 j.2.symm
      exact ⟨k, Subtype.ext hk⟩
  · rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact List.pairwise_iff_get.1 hp _ _ h

variable {W : AutomorphicData} (R : LLC W) {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ}
variable {R} {φ : (W.loc K (.inl v)).Par} {𝔣 : SymplecticTransfer.Fam n v} {z : Fin 𝔣.β.r → ℂ}
theorem mem_sum_sing {α ι : Type} [Fintype ι] {f : ι → α} {a} : a ∈ ∑ i, ({f i} : Multiset α) ↔ ∃ i, a = f i := by
  simp [Multiset.mem_sum]
end AutomorphicComparison
end
section
open NumberField IsDedekindDomain Filter Complex
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

theorem exists_realLFactorInv_eq_prod_gammaReal (a : RI) : ∃ M : Multiset ℂ, M.card = a.dim ∧ (∀ μ ∈ M, 0 ≤ μ.re) ∧
    ∀ s, a.RealWeilLFactorInv s = (M.map fun μ => (Gammaℝ (s + μ))⁻¹).prod := by
  rcases a with a | a
  · refine ⟨{a.2 * I + a.1.toNat}, by simp [RI.dim], by simp, fun s => by simp [RI.RealWeilLFactorInv, add_assoc]⟩
  · refine ⟨{a.2 * I + ((a.1 : ℕ) : ℂ) / 2, a.2 * I + ((a.1 : ℕ) : ℂ) / 2 + 1}, by simp [RI.dim], ?_,
      fun s => ?_⟩
    · have : (0 : ℝ) ≤ ((a.1 : ℕ) : ℝ) / 2 := by positivity
      intro μ hμ
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hμ
      rcases hμ with rfl | rfl <;> simp <;> linarith
    · simp only [RI.RealWeilLFactorInv, ← Gammaℝ_mul_Gammaℝ_add_one, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, mul_inv, add_assoc]

theorem exists_parameterLFactorInv_eq_prod_gammaReal (lf : LocalFacts W) (w : TotallyRealFieldInfinitePlace K) (φ : (W.loc K (.inr w)).Par) (B : ℝ)
    (h : ∀ a ∈ φ, |a.2| < B) : ∃ M : Multiset ℂ, M.card = parameterDim φ ∧ (∀ μ ∈ M, 0 < B + μ.re) ∧
    ∀ s, ParameterLFactorInv φ s = (M.map fun μ => (Gammaℝ (s + μ))⁻¹).prod := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp [ParameterLFactorInv]⟩
  | cons a φ ih =>
    obtain ⟨M, h1, h2, h3⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨N, g1, g2, g3⟩ := exists_realLFactorInv_eq_prod_gammaReal (W.re w a.1)
    have ha := abs_lt.1 (h a (Multiset.mem_cons_self _ _))
    refine ⟨N.map (fun μ : ℂ => (a.2 : ℂ) + μ) + M, ?_, fun μ hμ => ?_, fun s => ?_⟩
    · simp [parameterDim, g1, (lf.re_dim K w a.1).1] at h1 ⊢; exact h1
    · rcases Multiset.mem_add.1 hμ with hμ | hμ
      · obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.1 hμ
        have := g2 ν hν
        simp; linarith [ha.1]
      · exact h2 μ hμ
    · have := h3 s
      simp only [ParameterLFactorInv] at this ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons, this, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Function.comp_def]
      rw [lf.re_L, g3]; simp only [add_assoc]

theorem exists_parameterLFactorInv_eq_prod_finite (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) (φ : (W.loc K (.inl v)).Par) (B : ℝ)
    (h : ∀ a ∈ φ, |a.2| < B) : ∃ M : Multiset ℂ, (∀ α ∈ M, ‖α‖ < (qv v : ℝ) ^ B) ∧
    ∀ s : ℂ, ParameterLFactorInv φ s = (M.map fun α => 1 - α * (qv v : ℂ) ^ (-s)).prod := by
  have hq : (1 : ℝ) < qv v := by have := two_le_qv₂ v; exact_mod_cast this
  induction φ using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp [ParameterLFactorInv]⟩
  | cons a φ ih =>
    obtain ⟨M, h2, h3⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    obtain ⟨N, g2, g3⟩ := sh.fin K v a.1
    have ha := abs_lt.1 (h a (Multiset.mem_cons_self _ _))
    refine ⟨N.map (fun α => α * (qv v : ℂ) ^ (-(a.2 : ℂ))) + M, fun μ hμ => ?_, fun s => ?_⟩
    · rcases Multiset.mem_add.1 hμ with hμ | hμ
      · obtain ⟨ν, hν, rfl⟩ := Multiset.mem_map.1 hμ
        rw [norm_mul, norm_natCast_cpow_of_pos (by have := two_le_qv₂ v; omega)]
        calc ‖ν‖ * (qv v : ℝ) ^ (-(a.2 : ℂ)).re ≤ 1 * (qv v : ℝ) ^ (-(a.2 : ℂ)).re := by
              gcongr; exact g2 ν hν
          _ < _ := by
              rw [one_mul]; apply Real.rpow_lt_rpow_of_exponent_lt hq; simp; linarith [ha.1]
      · exact h2 μ hμ
    · have := h3 s
      simp only [ParameterLFactorInv] at this ⊢
      simp only [Multiset.map_cons, Multiset.prod_cons, this, g3, Multiset.map_add, Multiset.prod_add,
        Multiset.map_map, Function.comp_def, mul_assoc, ← cpow_add _ _ (residueCard_cast_ne_zero₇ v)]
      congr 3; ext α; congr 3; ring

def Mono (e : ℂ → ℂ) : Prop := ∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, e s = c * (A : ℂ) ^ s
theorem Mono.mul {e e' : ℂ → ℂ} (h : Mono e) (h' : Mono e') : Mono fun s => e s * e' s := by
  obtain ⟨c, A, a1, a2, a3⟩ := h; obtain ⟨c', A', b1, b2, b3⟩ := h'
  refine ⟨c * c', A * A', mul_ne_zero a1 b1, mul_pos a2 b2, fun s => ?_⟩
  simp only []; rw [a3, b3, ofReal_mul, mul_cpow_ofReal_nonneg a2.le b2.le]; ring
end AutomorphicComparison
end
end
section
open NumberField IsDedekindDomain Filter Complex Topology
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {K : TotallyRealSubfield}

theorem norm_lt {v : TotallyRealFieldFinitePlace K} {α s : ℂ} (h : ‖α‖ < (qv v : ℝ) ^ s.re) : ‖α * (qv v : ℂ) ^ (-s)‖ < 1 := by
  have hq : 0 < qv v := by have := two_le_qv₂ v; omega
  have hq' : (0 : ℝ) < qv v := by exact_mod_cast hq
  rw [norm_mul, norm_natCast_cpow_of_pos hq, neg_re, Real.rpow_neg hq'.le,
    mul_inv_lt_iff₀ (by positivity), one_mul]
  exact h
theorem parameterLFactorInv_ne_zero (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) (φ : (W.loc K (.inl v)).Par) {s : ℂ}
    (h : ∀ a ∈ φ, |a.2| < s.re) : ParameterLFactorInv φ s ≠ 0 := by
  obtain ⟨M, h1, h2⟩ := exists_parameterLFactorInv_eq_prod_finite sh v φ _ h
  rw [h2]
  refine Multiset.prod_ne_zero fun h0 => ?_
  obtain ⟨α, hα, e⟩ := Multiset.mem_map.1 h0
  have := norm_lt (h1 α hα)
  rw [← sub_eq_zero.1 e] at this; simp at this

theorem log_exists_hasSum_tracePow_exp_eq_inv_prod (M : Multiset ℂ) (X : ℂ) (h : ∀ α ∈ M, ‖α * X‖ < 1) : ∃ y,
    HasSum (fun k : ℕ => DirichletSeriesPositivity.trPow M (k + 1) * X ^ (k + 1) / (k + 1)) y ∧
      cexp y = ((M.map fun α => 1 - α * X).prod)⁻¹ := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, by simp [DirichletSeriesPositivity.trPow], by simp⟩
  | cons a M ih =>
    obtain ⟨y, h1, h2⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    have ha := h a (Multiset.mem_cons_self _ _)
    refine ⟨_, by
      convert (hasSum_taylorSeries_neg_log' ha).add h1 using 2 with k
      simp [DirichletSeriesPositivity.trPow, mul_pow]; ring, ?_⟩
    have : 1 - a * X ≠ 0 := fun e => by rw [← sub_eq_zero.1 e] at ha; simp at ha
    rw [exp_add, h2, exp_neg, exp_log this]; simp [mul_comm]

theorem parameterLFactorInv_unramified (lf : LocalFacts W) (sh : LocalFactorShape W) (v : TotallyRealFieldFinitePlace K) {φ : (W.loc K (.inl v)).Par}
    (u : Unr φ) (s : ℂ) : ParameterLFactorInv φ s = ((sat φ).map fun α => 1 - α * (qv v : ℂ) ^ (-s)).prod := by
  simp only [ParameterLFactorInv, sat, Multiset.map_map, Function.comp_def, lf.q_eq]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  rw [sh.unr K v _ (u a ha), mul_assoc, ofReal_natCast, ← cpow_add _ _ (residueCard_cast_ne_zero₇ v)]
  congr 3; ring

theorem eul_prod (lf : LocalFacts W) (sh : LocalFactorShape W) {θ : W.Fam K} {S : Finset (Pl K)} {s y : ℂ}
    (u : ∀ v, Sum.inl v ∉ S → Unr (θ (.inl v))) (hb : ∀ v, ∀ a ∈ θ v, |a.2| < s.re)
    (hy : HasSum (term (tr θ) S s) y) :
    HasProd (fun v : Out S => (ParameterLFactorInv (θ (.inl v.1)) s)⁻¹) (cexp y) := by
  have key : ∀ v : Out S, ∃ g, HasSum (fun k : ℕ => term (tr θ) S s (v, k)) g ∧
      cexp g = (ParameterLFactorInv (θ (.inl v.1)) s)⁻¹ := fun v => by
    have q2 : (2 : ℝ) ≤ qv v.1 := by exact_mod_cast two_le_qv₂ v.1
    obtain ⟨g, h1, h2⟩ := log_exists_hasSum_tracePow_exp_eq_inv_prod (sat (θ (.inl v.1))) ((qv v.1 : ℂ) ^ (-s)) fun α hα => norm_lt (by
      obtain ⟨a, ha, e⟩ := (lf.laws _ _).norm_sat (by rw [lf.q_eq]; linarith) (u _ v.2) hα
      rw [e, lf.q_eq]
      exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith [(abs_lt.1 (hb _ a ha)).1]))
    refine ⟨g, ?_, by rw [h2, parameterLFactorInv_unramified lf sh _ (u _ v.2)]⟩
    convert h1 using 2 with k
    simp only [term, tr]
    rw [← cpow_nat_mul]; push_cast; congr 3; ring
  choose g h1 h2 using key
  have := (hy.prod_fiberwise h1).cexp
  convert this using 1
  ext v; exact (h2 v).symm

end AutomorphicComparison
end
end
section
open NumberField IsDedekindDomain Filter Complex Topology
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {n : ℕ} {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}

theorem inv_ne {L : LocalFactorsTheory.LocalLFactorData} {x : ℝ} (h : L.Reg x) {s : ℂ} (hs : x ≤ s.re) : L.inv s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re]; linarith [h.1 j])))
    (Finset.prod_ne_zero_iff.2 fun j _ e => ?_)
  obtain ⟨q1, q2⟩ := h.2 j
  have q0 : 0 < L.q j := by linarith
  have := congrArg norm (sub_eq_zero.1 e)
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos q0, neg_re, Real.rpow_neg q0.le, norm_one,
    eq_mul_inv_iff_mul_eq₀ (by positivity), one_mul] at this
  linarith [Real.rpow_le_rpow_of_exponent_le q1.le hs]

end AutomorphicComparison
end
end
