import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointCardinality
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianProperFiniteIndexAbelianSubvariety
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

noncomputable section

universe u

namespace TorsionKernelFinite

section Hom

variable {R : Type u} [CommRing R] {G H : Scheme.{u}}
  {gG : G ⟶ Spec (CommRingCat.of R)} {gH : H ⟶ Spec (CommRingCat.of R)}

noncomputable def pointHom (LG : RelativeGroupLaw R gG) (LH : RelativeGroupLaw R gH)
    (u : SchemeHomOver gG gH)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    letI := LG.pointGroup t
    letI := LH.pointGroup t
    SchemeHomOver t gG →* SchemeHomOver t gH :=
  letI := LG.pointGroup t
  letI := LH.pointGroup t
  MonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp x u) (fun x y => hu t x y)

theorem hom_one (LG : RelativeGroupLaw R gG) (LH : RelativeGroupLaw R gH)
    (u : SchemeHomOver gG gH)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (LG.one t) u = LH.one t := by
  let := LG.pointGroup t
  let := LH.pointGroup t
  exact (pointHom LG LH u hu t).map_one

theorem hom_inv (LG : RelativeGroupLaw R gG) (LH : RelativeGroupLaw R gH)
    (u : SchemeHomOver gG gH)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x : SchemeHomOver t gG) :
    NeronModelInfra.schemeHomOverComp (LG.inv t x) u =
      LH.inv t (NeronModelInfra.schemeHomOverComp x u) := by
  let := LG.pointGroup t
  let := LH.pointGroup t
  exact (pointHom LG LH u hu t).map_inv x

end Hom

section Kernel

variable {R : Type u} [CommRing R] {G H : Scheme.{u}}
  {gG : G ⟶ Spec (CommRingCat.of R)} {gH : H ⟶ Spec (CommRingCat.of R)}

abbrev unitSection (LH : RelativeGroupLaw R gH) : Spec (CommRingCat.of R) ⟶ H :=
  (LH.one (𝟙 (Spec (CommRingCat.of R)))).1

theorem one_coe (LH : RelativeGroupLaw R gH) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) : (LH.one t).1 = t ≫ unitSection LH := by
  have h := LH.one_natural (𝟙 (Spec (CommRingCat.of R))) t t (Category.comp_id t)
  exact (congrArg Subtype.val h).symm

abbrev kerScheme (LH : RelativeGroupLaw R gH) (u : SchemeHomOver gG gH) : Scheme.{u} :=
  pullback u.1 (unitSection LH)

abbrev kerStr (LH : RelativeGroupLaw R gH) (u : SchemeHomOver gG gH) :
    kerScheme LH u ⟶ Spec (CommRingCat.of R) :=
  pullback.snd u.1 (unitSection LH)

abbrev kerι (LH : RelativeGroupLaw R gH) (u : SchemeHomOver gG gH) : kerScheme LH u ⟶ G :=
  pullback.fst u.1 (unitSection LH)

theorem kerι_comp (LH : RelativeGroupLaw R gH) (u : SchemeHomOver gG gH) :
    kerι LH u ≫ gG = kerStr LH u := by
  have h1 : kerι LH u ≫ gG = kerι LH u ≫ (u.1 ≫ gH) := congrArg (kerι LH u ≫ ·) u.2.symm
  rw [h1, ← Category.assoc, pullback.condition, Category.assoc,
    (LH.one (𝟙 (Spec (CommRingCat.of R)))).2, Category.comp_id]

scoped instance isClosedImmersion_unitSection [Subsingleton (Spec (CommRingCat.of R))]
    (LH : RelativeGroupLaw R gH) : IsClosedImmersion (unitSection LH) :=
  isClosedImmersion_of_comp_eq_id gH _ (LH.one (𝟙 (Spec (CommRingCat.of R)))).2

variable (LG : RelativeGroupLaw R gG) (LH : RelativeGroupLaw R gH) (u : SchemeHomOver gG gH)

def toG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (y : SchemeHomOver t (kerStr LH u)) : SchemeHomOver t gG :=
  ⟨y.1 ≫ kerι LH u, by rw [Category.assoc, kerι_comp, y.2]⟩

@[scoped simp]
theorem toG_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (y : SchemeHomOver t (kerStr LH u)) : (toG LH u y).1 = y.1 ≫ kerι LH u := rfl

theorem kernelInclusion_comp_eq_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (y : SchemeHomOver t (kerStr LH u)) :
    NeronModelInfra.schemeHomOverComp (toG LH u y) u = LH.one t := by
  apply Subtype.ext
  rw [NeronModelInfra.schemeHomOverComp_coe, toG_coe, one_coe, Category.assoc,
    pullback.condition, ← Category.assoc, y.2]

theorem toG_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} :
    Function.Injective (toG LH u (T := T) (t := t)) := by
  intro y y' h
  apply Subtype.ext
  apply pullback.hom_ext
  · exact congrArg Subtype.val h
  · rw [y.2, y'.2]

def ofG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t gG)
    (hx : NeronModelInfra.schemeHomOverComp x u = LH.one t) : SchemeHomOver t (kerStr LH u) :=
  ⟨pullback.lift x.1 t (by
      have h := congrArg Subtype.val hx
      rw [NeronModelInfra.schemeHomOverComp_coe, one_coe] at h
      exact h), pullback.lift_snd _ _ _⟩

@[scoped simp]
theorem toG_ofG {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t gG)
    (hx : NeronModelInfra.schemeHomOverComp x u = LH.one t) : toG LH u (ofG LH u x hx) = x :=
  Subtype.ext (pullback.lift_fst _ _ _)

theorem exists_kernelInclusion_eq_of_comp_eq_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t gG) (hx : NeronModelInfra.schemeHomOverComp x u = LH.one t) :
    ∃ y : SchemeHomOver t (kerStr LH u), toG LH u y = x :=
  ⟨ofG LH u x hx, toG_ofG LH u x hx⟩

theorem toG_transition {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (y : SchemeHomOver t (kerStr LH u)) :
    toG LH u (GoodReductionJacobian.schemeHomOverComp ψ hψ y) =
      GoodReductionJacobian.schemeHomOverComp ψ hψ (toG LH u y) :=
  Subtype.ext (Category.assoc _ _ _)

variable (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))

include hu in
theorem mul_mem_ker {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (y y' : SchemeHomOver t (kerStr LH u)) :
    NeronModelInfra.schemeHomOverComp (LG.mul t (toG LH u y) (toG LH u y')) u = LH.one t := by
  rw [hu, kernelInclusion_comp_eq_one, kernelInclusion_comp_eq_one, LH.one_mul]

include hu in
theorem inv_mem_ker {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (y : SchemeHomOver t (kerStr LH u)) :
    NeronModelInfra.schemeHomOverComp (LG.inv t (toG LH u y)) u = LH.one t := by
  let := LH.pointGroup t
  rw [hom_inv LG LH u hu, kernelInclusion_comp_eq_one]
  exact inv_one

noncomputable def kerLaw : RelativeGroupLaw R (kerStr LH u) where
  mul t y y' := ofG LH u (LG.mul t (toG LH u y) (toG LH u y')) (mul_mem_ker LG LH u hu t y y')
  one t := ofG LH u (LG.one t) (hom_one LG LH u hu t)
  inv t y := ofG LH u (LG.inv t (toG LH u y)) (inv_mem_ker LG LH u hu t y)
  mul_assoc t x y z := by
    apply toG_injective LH u
    simp only [toG_ofG]
    exact LG.mul_assoc t _ _ _
  one_mul t x := by
    apply toG_injective LH u
    simp only [toG_ofG]
    exact LG.one_mul t _
  mul_one t x := by
    apply toG_injective LH u
    simp only [toG_ofG]
    exact LG.mul_one t _
  inv_mul_cancel t x := by
    apply toG_injective LH u
    simp only [toG_ofG]
    exact LG.inv_mul_cancel t _
  mul_natural t t' ψ hψ x y := by
    apply toG_injective LH u
    rw [toG_transition]
    simp only [toG_ofG]
    rw [LG.mul_natural t t' ψ hψ, toG_transition, toG_transition]

@[scoped simp]
theorem toG_mul {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (y y' : SchemeHomOver t (kerStr LH u)) :
    toG LH u ((kerLaw LG LH u hu).mul t y y') = LG.mul t (toG LH u y) (toG LH u y') :=
  toG_ofG LH u _ (mul_mem_ker LG LH u hu t y y')

end Kernel


theorem locallyQuasiFinite_of_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [FormallyUnramified f] [LocallyOfFiniteType f] : LocallyQuasiFinite f := by
  refine ⟨fun {U} hU {V} hV e => ?_⟩
  have h1 := FormallyUnramified.formallyUnramified_appLE f hU hV e
  have h2 := f.finiteType_appLE hU hV e
  algebraize [(f.appLE U V e).hom]
  rw [RingHom.QuasiFinite]
  have : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := by
    rwa [← RingHom.formallyUnramified_algebraMap]
  have : Algebra.FiniteType Γ(Y, U) Γ(X, V) := by
    rwa [← RingHom.finiteType_algebraMap]
  have : Algebra.EssFiniteType Γ(Y, U) Γ(X, V) := inferInstance
  infer_instance

theorem finite_carrier_of_smoothOfRelativeDimension_zero {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 0 f] [QuasiCompact f] :
    Finite X := by
  have : Etale f := (Etale.iff_smoothOfRelativeDimension_zero (f := f)).2 inferInstance
  have : LocallyQuasiFinite f := locallyQuasiFinite_of_formallyUnramified f
  have h := f.finite_preimage_singleton (IsLocalRing.closedPoint K)
  exact Set.finite_univ_iff.mp (h.subset fun x _ => Subsingleton.elim _ _)


end TorsionKernelFinite
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint.TorsionKernelFinite"

open TorsionKernelFinite

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {G H : Scheme.{u}}
    {gG : G ⟶ Spec (CommRingCat.of k)} {gH : H ⟶ Spec (CommRingCat.of k)}
    [IsProper gG] [IsSeparated gH] [LocallyOfFiniteType gH]
    (LG : RelativeGroupLaw k gG) (LH : RelativeGroupLaw k gH)
    (hGc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t gG),
      LG.mul t x y = LG.mul t y x)
    (u : SchemeHomOver gG gH)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))
    (n : ℕ) (hn : 2 ≤ n) (hnk : (n : k) ≠ 0)
    (hinj : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gG,
      LG.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x →
        NeronModelInfra.schemeHomOverComp x u = LH.one (𝟙 (Spec (CommRingCat.of k))) →
          x = LG.one (𝟙 (Spec (CommRingCat.of k)))) :
    {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gG |
      NeronModelInfra.schemeHomOverComp x u = LH.one (𝟙 (Spec (CommRingCat.of k)))}.Finite := by

  set pt := 𝟙 (Spec (CommRingCat.of k)) with hpt

  let N : Scheme.{u} := kerScheme LH u
  let gN : N ⟶ Spec (CommRingCat.of k) := kerStr LH u
  let LN : RelativeGroupLaw k gN := kerLaw LG LH u hu

  have : IsProper gN := by
    have h : kerι LH u ≫ gG = gN := kerι_comp LH u
    rw [← h]
    infer_instance

  obtain ⟨A, fA, LA, d, ι, hAc, hAb, hsm, hι, hhom, S, hS, hcos⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_abelianSchemePropertyBundle_isClosedImmersion_finiteIndex_of_isProper
      k LN
  have := hsm
  have := hι
  have : IsProper fA := hAb.proper

  let j : SchemeHomOver pt fA → SchemeHomOver pt gG :=
    fun a => toG LH u (NeronModelInfra.schemeHomOverComp a ι)
  have hj_ker : ∀ a, NeronModelInfra.schemeHomOverComp (j a) u = LH.one pt :=
    fun a => kernelInclusion_comp_eq_one LH u _
  have hj_mul : ∀ a b, j (LA.mul pt a b) = LG.mul pt (j a) (j b) := by
    intro a b
    simp only [j, hhom]
    exact toG_mul LG LH u hu pt _ _
  have hj_one : j (LA.one pt) = LG.one pt := by
    let := LG.pointGroup pt
    have h : j (LA.one pt) * j (LA.one pt) = j (LA.one pt) := by
      rw [show j (LA.one pt) * j (LA.one pt) = LG.mul pt (j (LA.one pt)) (j (LA.one pt)) from rfl,
        ← hj_mul, LA.one_mul]
    exact mul_eq_left.mp h
  have hj_nsmul : ∀ (m : ℕ) a, j (LA.nsmul pt m a) = LG.nsmul pt m (j a) := by
    intro m a
    induction m with
    | zero => exact hj_one
    | succ m ih => rw [LA.nsmul_succ, LG.nsmul_succ, hj_mul, ih]
  have hj_inj : Function.Injective j := by
    intro a b h
    have h1 := toG_injective LH u h
    have h2 := congrArg Subtype.val h1
    simp only [NeronModelInfra.schemeHomOverComp_coe] at h2
    exact Subtype.ext ((cancel_mono ι.1).mp h2)

  rcases Nat.eq_zero_or_pos d with hd | hd
  ·
    subst hd
    have : Finite A := finite_carrier_of_smoothOfRelativeDimension_zero fA
    have hAfin : (Set.univ : Set (SchemeHomOver pt fA)).Finite := by
      have : Finite (SchemeHomOver pt fA) :=
        Finite.of_injective _ (pointEquivClosedPoint fA).injective
      exact Set.finite_univ

    have hNfin : (Set.univ : Set (SchemeHomOver pt gN)).Finite := by
      refine ((hS.prod hAfin).image
        (fun p : SchemeHomOver pt gN × SchemeHomOver pt fA =>
          LN.mul pt p.1 (NeronModelInfra.schemeHomOverComp p.2 ι))).subset ?_
      intro x _
      obtain ⟨s, hs, a, rfl⟩ := hcos x
      exact ⟨(s, a), ⟨hs, Set.mem_univ _⟩, rfl⟩

    refine ((hNfin.image (toG LH u)).subset ?_)
    intro x hx
    obtain ⟨y, rfl⟩ := exists_kernelInclusion_eq_of_comp_eq_one LH u x hx
    exact ⟨y, Set.mem_univ _, rfl⟩
  ·
    exfalso
    have hcard := GoodReductionJacobian.RelativeGroupLaw.natCard_isTorsionPoint_eq_pow_of_natCast_ne_zero
      k fA LA hAc hAb d n hnk
    have hlt : 1 < Nat.card {x : SchemeHomOver pt fA // LA.IsTorsionPoint pt n x} := by
      rw [hcard]
      exact Nat.one_lt_pow (by omega) (by omega)
    have : Finite {x : SchemeHomOver pt fA // LA.IsTorsionPoint pt n x} :=
      Nat.finite_of_card_ne_zero (by omega)
    have : Nontrivial {x : SchemeHomOver pt fA // LA.IsTorsionPoint pt n x} :=
      (Finite.one_lt_card_iff_nontrivial).mp hlt
    obtain ⟨⟨a, ha⟩, hne⟩ :=
      exists_ne (⟨LA.one pt, LA.isTorsionPoint_unit pt n⟩ :
        {x : SchemeHomOver pt fA // LA.IsTorsionPoint pt n x})
    have hne' : a ≠ LA.one pt := fun h => hne (Subtype.ext h)

    have htors : LG.IsTorsionPoint pt n (j a) := by
      show LG.nsmul pt n (j a) = LG.one pt
      rw [← hj_nsmul, ha, hj_one]
    have hone := hinj (j a) htors (hj_ker a)
    rw [← hj_one] at hone
    exact hne' (hj_inj hone)
end
end S_GoodReductionJacobian_RelativeGroupLaw_finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint
    (k : Type u) [Field k] [IsAlgClosed k] {G H : Scheme.{u}}
    {gG : G ⟶ Spec (CommRingCat.of k)} {gH : H ⟶ Spec (CommRingCat.of k)}
    [IsProper gG] [IsSeparated gH] [LocallyOfFiniteType gH]
    (LG : RelativeGroupLaw k gG) (LH : RelativeGroupLaw k gH)
    (hGc : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t gG),
      LG.mul t x y = LG.mul t y x)
    (u : SchemeHomOver gG gH)
    (hu : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t gG),
      NeronModelInfra.schemeHomOverComp (LG.mul t x y) u =
        LH.mul t (NeronModelInfra.schemeHomOverComp x u)
          (NeronModelInfra.schemeHomOverComp y u))
    (n : ℕ) (hn : 2 ≤ n) (hnk : (n : k) ≠ 0)
    (hinj : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gG,
      LG.IsTorsionPoint (𝟙 (Spec (CommRingCat.of k))) n x →
        NeronModelInfra.schemeHomOverComp x u = LH.one (𝟙 (Spec (CommRingCat.of k))) →
          x = LG.one (𝟙 (Spec (CommRingCat.of k)))) :
    {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) gG |
      NeronModelInfra.schemeHomOverComp x u = LH.one (𝟙 (Spec (CommRingCat.of k)))}.Finite := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_finite_setOf_schemeHomOverComp_eq_one_of_isProper_of_forall_isTorsionPoint.solution
end
