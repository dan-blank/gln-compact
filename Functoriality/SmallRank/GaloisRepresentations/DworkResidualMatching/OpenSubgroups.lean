import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
namespace L
open PolarisedDeformation

theorem alg (F : Fld) (z : Kb) : ∃ P : Kb[X], P ≠ 0 ∧ ∀ h : FunctionFieldGaloisGroup F, P.IsRoot (h.1 z) := by
  let φ : F[X] →+* Qb[X] := mapRingHom (algebraMap F Qb)
  let a1 : Algebra F[X] Qb[X] := φ.toAlgebra
  have hFQ : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have hC : ∀ a : Qb, IsIntegral F[X] (C a : Qb[X]) := by
    intro a
    obtain ⟨m, hm, he⟩ : IsIntegral F a := Algebra.IsIntegral.isIntegral a
    refine ⟨m.map C, hm.map _, ?_⟩
    rw [eval₂_map]
    have e : (algebraMap F[X] Qb[X]).comp C = (C : Qb →+* Qb[X]).comp (algebraMap F Qb) := by
      refine RingHom.ext fun x => ?_
      show φ (C x) = _
      simp [φ]
    rw [e, ← hom_eval₂, he, map_zero]
  have hX : IsIntegral F[X] (X : Qb[X]) := by
    have h := isIntegral_algebraMap (R := F[X]) (A := Qb[X]) (x := X)
    have e : algebraMap F[X] Qb[X] X = X := by
      show φ X = X
      simp [φ]
    rwa [e] at h
  have h1 : Algebra.IsIntegral F[X] Qb[X] := ⟨fun q => by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => exact hp.add hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      exact (hC a).mul (hX.pow n)⟩
  have h2 : Algebra.IsAlgebraic Qb[X] Kb :=
    ⟨fun x => (IsFractionRing.isAlgebraic_iff Qb[X] (FractionRing Qb[X]) Kb).2 (Algebra.IsAlgebraic.isAlgebraic x)⟩
  have h3 : Algebra.IsAlgebraic F[X] Kb := Algebra.IsAlgebraic.trans F[X] Qb[X] Kb
  obtain ⟨p, hp0, hp⟩ := h3.isAlgebraic z
  have hinj : Function.Injective (algebraMap F[X] Kb) := by
    have e1 : Function.Injective (algebraMap Qb[X] Kb) := by
      rw [IsScalarTower.algebraMap_eq Qb[X] (FractionRing Qb[X]) Kb]
      exact (algebraMap (FractionRing Qb[X]) Kb).injective.comp (IsFractionRing.injective Qb[X] (FractionRing Qb[X]))
    exact e1.comp (Polynomial.map_injective _ (algebraMap F Qb).injective)
  refine ⟨p.map (algebraMap F[X] Kb), (Polynomial.map_ne_zero_iff hinj).2 hp0, fun h => ?_⟩
  have e : ((h.1 : Kb ≃+* Kb) : Kb →+* Kb).comp (algebraMap F[X] Kb) = algebraMap F[X] Kb := by
    refine RingHom.ext fun x => ?_
    show h.1 (algebraMap F[X] Kb x) = _
    rw [IsScalarTower.algebraMap_apply F[X] Qb[X] Kb x]
    exact h.2 x
  have k := hom_eval₂ p (algebraMap F[X] Kb) ((h.1 : Kb ≃+* Kb) : Kb →+* Kb) z
  have hp' : eval₂ (algebraMap F[X] Kb) z p = 0 := hp
  rw [e, hp', map_zero] at k
  rw [IsRoot, eval_map]
  exact k.symm

end L

theorem fi : OpenSubgroupFiniteIndex₂ := by
  rintro F K ⟨T, hT⟩
  choose P hP0 hP using fun z => L.alg F z
  let f : FunctionFieldGaloisGroup F → (T → Kb) := fun h z => h.1 z
  have hfin : (Set.range f).Finite :=
    (Set.Finite.pi' fun z : T => Polynomial.finite_setOfPred_isRoot (hP0 z)).subset (by
      rintro _ ⟨h, rfl⟩ z
      exact hP z h)
  have := hfin.to_subtype
  let g : Set.range f → FunctionFieldGaloisGroup F ⧸ K := fun r => QuotientGroup.mk r.2.choose
  have hg : Function.Surjective g := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H h =>
      let r : Set.range f := ⟨f h, h, rfl⟩
      have hc : f r.2.choose = f h := r.2.choose_spec
      refine ⟨r, QuotientGroup.eq.2 (hT _ fun z hz => ?_)⟩
      have e : r.2.choose.1 z = h.1 z := congrFun hc ⟨z, hz⟩
      show (r.2.choose.1).symm (h.1 z) = z
      rw [← e]
      exact RingEquiv.symm_apply_apply _ _
  have : Finite (FunctionFieldGaloisGroup F ⧸ K) := Finite.of_surjective g hg
  exact Subgroup.finiteIndex_of_finite_quotient

namespace L
open PolarisedDeformation
section
variable {L : Fld} {S : Sg (kp L)} {n : ℕ} {K : Type} [Field K]

theorem rho_one (A : PolarisedRepWithAdjoint S L n K) : A.ρ 1 = 1 := by
  have h1 : S.σ 1 ∈ Gal L := by rw [map_one]; exact one_mem _
  have := A.mul 1 1 h1 h1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem innerAut_one_val : C.inn ((1 : GL (Fin n) K)).val = id := by
  funext M
  simp [C.inn]

theorem ad_one (A : PolarisedRepWithAdjoint S L n K) {h : FunctionFieldGaloisGroup (kp L)} (h1 : S.σ h ∈ Gal L) (h2 : A.ρ h = 1) : A.Ad h = 1 := by
  apply DFunLike.coe_injective
  rw [A.adi h h1, h2, innerAut_one_val]
  rfl

theorem gal_le (hC : CM (kp L) L) {g : G} (hg : g ∈ Gal L) : g ∈ Gal (kp L) :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x (hC.le hx)

theorem gal_conj (hC : CM (kp L) L) {s g : G} (hs : s ∈ Gal (kp L)) (hg : g ∈ Gal L) : s * g * s⁻¹ ∈ Gal L := by
  by_cases h : s ∈ Gal L
  · exact mul_mem (mul_mem h hg) (inv_mem h)
  · refine hC.two _ (mul_mem hs (gal_le hC hg)) _ (inv_mem hs) (fun h' => h ?_) (fun h' => h (by simpa using inv_mem h'))
    simpa using mul_mem h' (inv_mem hg)

theorem Ad_eq_one_of_sigma_eq_one {q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)} {om : G →* (kl q)ˣ}
    (hB : IsTargetRep B T om) (h : FunctionFieldGaloisGroup (kp L)) (h1 : S.σ h = 1) : B.Ad h = 1 := by
  have g1 : S.σ h ∈ Gal L := by rw [h1]; exact one_mem _
  have e := hB.hom 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at e
  exact ad_one B g1 (by rw [hB.hρ h g1, h1, mul_eq_left.1 e.symm])

theorem constEmbedding_inj {x y : Qb} (h : kc x = kc y) : x = y :=
  ((algebraMap Qb[X] Kb).comp (C : Qb →+* Qb[X])).injective h

theorem exists_finset_fixing_mem_gal (M : Fld) (hM : FiniteDimensional ℚ M) : ∃ T : Finset Qb, ∀ g : G, (∀ x ∈ T, g x = x) → g ∈ Gal M := by
  let b := Module.finBasis ℚ M
  refine ⟨Finset.univ.image (fun i => ((b i : M) : Qb)), fun g hg => ?_⟩
  have e : (g.toLinearMap.comp M.val.toLinearMap) = M.val.toLinearMap :=
    b.ext fun i => hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact (IntermediateField.mem_fixingSubgroup_iff M g).2 fun x hx => LinearMap.congr_fun e ⟨x, hx⟩

theorem exists_finset_Ad_eq_one_of_fixes {q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)} {om : G →* (kl q)ˣ}
    (hB : IsTargetRep B T om) : ∃ Tf : Finset Kb, ∀ h : FunctionFieldGaloisGroup (kp L), S.σ h ∈ Gal L → (∀ z ∈ Tf, h.1 z = z) → B.Ad h = 1 := by
  obtain ⟨M, hM, hT⟩ := hB.sm
  obtain ⟨U, hU⟩ := exists_finset_fixing_mem_gal M hM
  refine ⟨U.image kc, fun h h1 h2 => ad_one B h1 ?_⟩
  rw [hB.hρ h h1]
  refine hT _ h1 (hU _ fun x hx => ?_)
  have := h2 _ (Finset.mem_image_of_mem kc hx)
  rw [S.act] at this
  exact constEmbedding_inj this

end
end L

end DworkFamily.R
