import Mathlib
import ZilberPink.Modular.Reduction.Statement
import ZilberPink.Modular.Reduction.FieldEmbeddings
import ZilberPink.ModularCurves.GeneralField.DescentMain
import ZilberPink.ModularCurves.GeneralField.Algebraicity
import ZilberPink.ModularCurves.GeneralField.LargeOrbitsConditional
import ZilberPink.ModularCurves.JInvariant.Lemmas
import ZilberPink.ModularCurves.LocalBranches.Germs
import ZilberPink.ModularCurves.LocalBranches.ImplicitFunction
import ZilberPink.ModularCurves.LocalBranches.LocalInverse
import ZilberPink.ModularCurves.LocalBranches.PointNeighbourhood
import ZilberPink.ModularCurves.LocalBranches.Dichotomy
import ZilberPink.ModularCurves.JInvariant.Surjectivity
import ZilberPink.ModularCurves.Analysis.TaylorEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

def relPoly {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Qb)) : MvPolynomial (Fin n) Qb :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.toMv (r := 0) Ψ)

theorem aeval_relPoly {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial Qb)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (relPoly i k Ψ) =
      Polynomial.evalEval (v i) (v k) (ZilberPinkModularCurves.C.mapBivariatePolynomial Qb Ψ) := by
  unfold relPoly
  rw [MvPolynomial.aeval_rename, ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.aeval_toMv]
  rfl

theorem modRel_spread {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) Qb, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap Qb ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : ModRel N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ ComplexZeroSet q) :
    ModRel N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (ZilberPinkModularCurves.not_modRel_zero _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := ZilberPinkModularCurves.C.C3_holds N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (relPoly i k (Ψ j)) (by rw [aeval_relPoly]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, aeval_relPoly] at h2
  exact h2

theorem T5b_holds : ZilberPinkModular.Z.T5b := by
  intro n q _ x hx hgen
  have part1 : ∀ (N : ℕ) (i k : Fin n), ModRel N (x i) (x k) → ∀ y ∈ ComplexZeroSet q, ModRel N (y i) (y k) :=
    fun N i k hN y hy => modRel_spread q x hgen N i k hN y hy
  refine ⟨part1, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcv⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hcv x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hcv⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := hcv x (Set.mem_singleton x)
      obtain ⟨N, hN2, hNc⟩ := (ZilberPinkModularCurves.J.isCMIffModularRelSelf_holds c).1 hc
      have hcQ : c ∈ algebraicClosure ℚ ℂ := ZilberPinkModularCurves.C.modularRelSelfAlgebraic_holds N hN2 c hNc
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, hcQ⟩ : Qb)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => part1 N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

theorem aeval_map_incl {σ : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem map_map_incl {σ : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap k1 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem indep_of_le {ι : Type} {K0 k1 : IntermediateField ℚ ℂ} (h : K0 ≤ k1) {y : ι → ℂ}
    (hy : AlgebraicIndependent k1 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [aeval_map_incl h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem aeval_mk {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem c_side {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (SC : Type) (_ : Finite SC) (g : SC → Fin n), Nat.card SC = ZilberPinkModular.transcendenceDimension q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_mk, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨SC, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite SC := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : ZilberPinkModular.transcendenceDimension q = Nat.card SC := by
    unfold ZilberPinkModular.transcendenceDimension
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : SC → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : SC → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨SC, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem descent {n : ℕ} (k1 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {SC : Type} (g : SC → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent k1 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [aeval_mk, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap k1 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, aeval_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have h6 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h6, map_zero])

theorem alg_frac {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (hv : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, hv c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem embed_indep (h3a : T3a) (h3b : T3b) (k1 : IntermediateField ℚ ℂ) (hk1 : Countable k1)
    {L : Type} [Field L] [Algebra k1 L] {n : ℕ} (xL : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin k1 (Set.range xL)) L] {SC : Type} (g : SC → Fin n)
    (hu : AlgebraicIndependent k1 (fun s => xL (g s))) :
    ∃ ι : L →ₐ[k1] ℂ, AlgebraicIndependent k1 (fun s => ι (xL (g s))) := by
  classical
  obtain ⟨u, hsu, hut, hub⟩ := exists_isTranscendenceBasis_between (R := k1)
    (Set.range (fun s => xL (g s))) (Set.range xL) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range xL).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent k1 b := hub.1.comp e.symm e.symm.injective
  have hrb : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have halgb : Algebra.IsAlgebraic (IntermediateField.adjoin k1 (Set.range b)) L := by
    rw [hrb]
    exact hub.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a k1 hk1 (Nat.card u)
  obtain ⟨ι, hι⟩ := h3b k1 L (Nat.card u) b hb halgb t ht
  have hmem : ∀ s, xL (g s) ∈ u := fun s => hsu ⟨s, rfl⟩
  let φ : SC → Fin (Nat.card u) := fun s => e ⟨xL (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : xL (g s) = xL (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (xL (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = xL (g s) := by
      show ((e.symm (e ⟨xL (g s), hmem s⟩) : u) : L) = xL (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (xL (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem indep_frac {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem aeval_frac {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem k_side (h3a : T3a) (h3b : T3b) {n : ℕ} (k1 : IntermediateField ℚ ℂ)
    (hk1 : Countable k1) (p : Ideal (MvPolynomial (Fin n) k1)) [p.IsPrime]
    {SC : Type} (g : SC → Fin n)
    (hind : AlgebraicIndependent k1 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) k1, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent k1 (fun s => x (g s)) := by
  classical
  haveI := alg_frac (K := k1) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_mk, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := indep_frac (K := k1) _ hind
  obtain ⟨ι, hι⟩ := embed_indep h3a h3b k1 hk1
    (fun i => algebraMap (MvPolynomial (Fin n) k1 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) k1,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) k1 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [aeval_frac, aeval_mk]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) k1 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) k1 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) k1 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem exists_point (h3a : T3a) (h3b : T3b) {n : ℕ} (k1 : IntermediateField ℚ ℂ)
    (hk1 : Countable k1) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (gs : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (gs : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k1 ℂ))) :
    ∃ x ∈ ComplexZeroSet q, (∃ (SC : Type) (_ : Finite SC) (y : SC → Fin n), Nat.card SC = ZilberPinkModular.transcendenceDimension q ∧
        AlgebraicIndependent k1 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) k1, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap k1 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap k1 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨SC, hfin, g, hcard, hC⟩ := c_side q
  obtain ⟨x, hrel, hvan, hind⟩ :=
    k_side h3a h3b k1 hk1 (q.comap (MvPolynomial.map (algebraMap k1 ℂ))) g (descent k1 q g hC)
  refine ⟨x, ?_, ⟨SC, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (gs : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap k1 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact hvan G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem T5a_of (h3a : T3a) (h3b : T3b) : T5a := by
  intro n q hq K0 hK0
  classical
  obtain ⟨gs, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let Cs : Finset ℂ := gs.biUnion (fun g => g.coeffs)
  let Sg : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (Cs : Set ℂ)
  let k1 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ Sg
  have hSg : Sg.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union Cs.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (ZilberPinkModularCurves.C.FieldTowerAndLegendreCurveLemmas.isIntegral_of_mem_algebraicClosure z hz).isAlgebraic)
  have hk1 : Countable k1 := by
    have e : (k1 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ Sg) : Set ℂ) := by
      show ((k1.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ Sg)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ Sg) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hSg)
    have h3 : ((k1 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hK0k : K0 ≤ k1 := fun z hz => IntermediateField.subset_adjoin ℚ Sg (Or.inl (Or.inl hz))
  have hQk : algebraicClosure ℚ ℂ ≤ k1 :=
    fun z hz => IntermediateField.subset_adjoin ℚ Sg (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ gs, g ∈ Set.range (MvPolynomial.map (algebraMap k1 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ k1 :=
      IntermediateField.subset_adjoin ℚ Sg (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨SC, _, y, hcard, hind⟩, hrel⟩ := exists_point h3a h3b k1 hk1 q hq gs hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have hind0 : AlgebraicIndependent K0 (fun s => x (y s)) := indep_of_le hK0k hind
    unfold ZilberPinkModular.rk
    rw [← hcard]
    calc ((Nat.card SC : ℕ) : ℕ∞) = ENat.card SC := (ENat.card_eq_coe_natCard SC).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := hind0.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact hind0.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion hQk : _ →+* k1) F)
      (by rw [aeval_map_incl hQk]; exact hF)
    rwa [map_map_incl] at h1

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P

noncomputable section

def constO : ℂ →+* O where
  toFun := O.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem isUnit_of_ev {f : O} (hf : ev f ≠ 0) : IsUnit f := by
  have hf0 : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := ZilberPinkModularCurves.P.P0_holds.2.1 f hf0
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, ev_coordinateGerm, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem ev_eval₂ {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (Y : σ → O) (F : MvPolynomial σ k0) :
    ev (MvPolynomial.eval₂ (constO.comp (algebraMap k0 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem base_map (k0 : Type) [Field k0] [Algebra k0 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent k0 (fun i : I => x0 i))
    (Y : I → O) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ φ0 : IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) →+* O,
      (∀ a, ev (φ0 a) = a) ∧
      (∀ i : I, φ0 ⟨x0 i, IntermediateField.subset_adjoin k0 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : k0, φ0 (algebraMap k0 _ c) = constO (algebraMap k0 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin k0 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I k0) ≃ₐ[k0] IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I k0,
      ((E (algebraMap (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I k0 →+* O := MvPolynomial.eval₂Hom (constO.comp (algebraMap k0 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [ev_eval₂]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I k0), IsUnit (ψ y) := by
    intro y
    apply isUnit_of_ev
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I k0) →+* O :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I k0)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have hev : ev.comp lift = (algebraMap (IntermediateField.adjoin k0 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I k0) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I k0))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I k0)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun hev (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin k0 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply k0 (MvPolynomial I k0) (FractionRing (MvPolynomial I k0)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P

noncomputable section

theorem ext_field {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (φ0 : K1 →+* O) (hφ0 : ∀ a, ev (φ0 a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* O, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = φ0 a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 O := φ0.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have hmapev : ((minpoly K1 pb.gen).map φ0).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext hφ0
  have hroot : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hne : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hmult : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos hne).2 hroot
    omega
  obtain ⟨y, hy0, hyr⟩ := ZilberPinkModularCurves.P.P1_holds ((minpoly K1 pb.gen).map φ0) (pb.gen : ℂ)
    (by rw [hmapev]; exact hmult)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let evA : O →ₐ[K1] ℂ := { ev with commutes' := fun a => hφ0 a }
  have hext : evA.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun hext z

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

open ZilberPinkModularCurves.P Filter Topology

noncomputable section

theorem modularJComplex_eq_on_upperHalfPlane {z : ℂ} (hz : 0 < z.im) : ZilberPinkModular.modularJComplex z = ZilberPinkModularCurves.modularJComplex₂ z := by
  unfold ZilberPinkModular.modularJComplex ZilberPinkModularCurves.modularJComplex₂
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem shift_analytic {z0 : ℂ} (hz0 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => ZilberPinkModular.modularJComplex (z0 + s)) 0 := by
  have h := ZilberPinkModularCurves.P.LocalBranches.analyticAt_jInvariant_add (z0 := z0) hz0
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((ZilberPinkModularCurves.A.TaylorAndDominanceEstimates.hc_open).mem_nhds hz0)] with s hs
  exact (modularJComplex_eq_on_upperHalfPlane hs).symm

theorem germ_aeval {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ k0) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : G0) =
      MvPolynomial.eval₂ ((O.subtype.comp constO).comp (algebraMap k0 ℂ))
        (fun k => ((H k : ℂ → ℂ) : G0)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem analytic_aeval {k0 σ : Type} [Field k0] [Algebra k0 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ k0) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

end

end ZilberPinkModular.Z.ArcsAndGenericRelations

namespace ZilberPinkModular.Z.ArcsAndGenericRelations

theorem T5a_holds : ZilberPinkModular.Z.T5a := T5a_of ZilberPinkModular.Z.FieldEmbeddingLifts.T3a_holds ZilberPinkModular.Z.FieldEmbeddingLifts.T3b_holds

end ZilberPinkModular.Z.ArcsAndGenericRelations
