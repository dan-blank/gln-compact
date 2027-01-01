import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianKernelRank
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_isFinite_endKerStr_and_endDegree_ne_zero_of_hom_of_schemeHomOverComp_eq_nsmul


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace KerFinSol

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem preimage_base_singleton_eq_univ (s : ↥(Spec (CommRingCat.of K))) :
    f.base ⁻¹' {s} = Set.univ := by
  have : Subsingleton ↥(Spec (CommRingCat.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _

theorem connectedSpace (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace A := by
  have h := hA.connectedFibres (IsLocalRing.closedPoint K)
  have h' : _root_.IsConnected (Set.univ : Set A) := by
    rw [← preimage_base_singleton_eq_univ (f := f) (IsLocalRing.closedPoint K)]
    exact h
  exact connectedSpace_iff_univ.mpr h'

theorem locallyOfFiniteType (hA : AbelianSchemePropertyBundle K f) : LocallyOfFiniteType f := by
  have := hA.smooth
  infer_instance

theorem one_comp (L : RelativeGroupLaw K f) (γ : SchemeHomOver f f)
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ)) :
    (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ γ.1 = (L.one (𝟙 (Spec (CommRingCat.of K)))).1 := by
  let := L.pointGroup (𝟙 (Spec (CommRingCat.of K)))
  have h := hγ (𝟙 _) (L.one _) (L.one _)
  rw [L.one_mul] at h

  have : NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of K)))) γ = L.one _ := by
    have h' : (NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of K)))) γ : SchemeHomOver _ f) =
        NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of K)))) γ *
          NeronModelInfra.schemeHomOverComp (L.one (𝟙 (Spec (CommRingCat.of K)))) γ := h
    exact mul_eq_left.mp h'.symm
  have := congrArg Subtype.val this
  rw [NeronModelInfra.schemeHomOverComp_coe] at this
  exact this

end KerFinSol

open KerFinSol in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (g : ℕ) [SmoothOfRelativeDimension g f]
    (β γ : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    (hγ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
        L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ))
    (M : ℕ) (hM : M ≠ 0)
    (hβγ : NeronModelInfra.schemeHomOverComp β γ = L.nsmul f M RelativeGroupLaw.idPoint) :
    IsFinite (L.endKerStr β) ∧ L.endDegree β ≠ 0 := by

  let e : Spec (CommRingCat.of K) ⟶ A := (L.one (𝟙 (Spec (CommRingCat.of K)))).1
  have : IsProper f := hA.proper
  have : IsClosedImmersion e := by
    have : IsClosedImmersion (e ≫ f) := by
      rw [show e ≫ f = 𝟙 _ from (L.one (𝟙 (Spec (CommRingCat.of K)))).2]; infer_instance
    exact IsClosedImmersion.of_comp e f

  have hγ1 : e ≫ γ.1 = e := one_comp L γ hγ
  have hsq : L.endKerι β ≫ L.schemeNsmul M = L.endKerStr β ≫ e := by
    have : L.schemeNsmul M = β.1 ≫ γ.1 := by
      show (L.nsmul f M RelativeGroupLaw.idPoint).1 = β.1 ≫ γ.1
      rw [← hβγ, NeronModelInfra.schemeHomOverComp_coe]
    rw [this, ← Category.assoc, RelativeGroupLaw.endKerι_comp, Category.assoc, hγ1]
  let j : L.endKer β ⟶ L.schemeKer M := pullback.lift (L.endKerι β) (L.endKerStr β) hsq
  have hj1 : j ≫ pullback.fst (L.schemeNsmul M) e = L.endKerι β := pullback.lift_fst _ _ _
  have hj2 : j ≫ L.schemeKerStr M = L.endKerStr β := pullback.lift_snd _ _ _
  have : IsClosedImmersion (L.endKerι β) := by
    show IsClosedImmersion (pullback.fst β.1 e); infer_instance
  have : IsClosedImmersion (pullback.fst (L.schemeNsmul M) e) := inferInstance
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ pullback.fst (L.schemeNsmul M) e) := by rw [hj1]; infer_instance
    exact IsClosedImmersion.of_comp j (pullback.fst (L.schemeNsmul M) e)
  have : IsFinite (L.schemeKerStr M) :=
    (GoodReductionJacobian.RelativeGroupLaw.isFinite_schemeKerStr_and_finrank_eq_pow_and_finrank_schemeNsmul_eq_pow
      K f L hc hA g M hM).1
  have hfin : IsFinite (L.endKerStr β) := by rw [← hj2]; infer_instance
  refine ⟨hfin, ?_⟩

  have : IsFinite β.1 := GoodReductionJacobian.RelativeGroupLaw.isFinite_of_isFinite_endKerStr K f L β hβ
  have : Flat β.1 := GoodReductionJacobian.AbelianSchemePropertyBundle.flat_of_isFinite K hA β
  have : LocallyOfFiniteType f := locallyOfFiniteType hA
  have : PreconnectedSpace A := by have := connectedSpace hA; infer_instance
  have h := (GoodReductionJacobian.RelativeGroupLaw.surjective_and_endDegree_eq_finrank_of_isFinite_of_flat K f L β).2.1
  exact Nat.pos_iff_ne_zero.mp h
