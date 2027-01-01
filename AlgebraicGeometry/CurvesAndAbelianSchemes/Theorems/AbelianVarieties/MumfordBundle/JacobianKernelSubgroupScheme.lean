import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.JacobianKernelClosedSubscheme
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceMultiplicative
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.SliceAtIdentityTrivial
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed


p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry NeronModelInfra~schemeHomOverComp~schemeHomOverComp_coe GoodReductionJacobian AlgebraicGeometry.Polarisation"

namespace MumfordBundleKernelGroup

universe u

section Points

variable {R : Type u} [CommRing R] {A K : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)} (ι : K ⟶ A)

def toA {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (P : SchemeHomOver t (ι ≫ f)) :
    SchemeHomOver t f :=
  ⟨P.1 ≫ ι, by rw [Category.assoc]; exact P.2⟩

@[scoped simp] theorem toA_coe {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (P : SchemeHomOver t (ι ≫ f)) : (toA ι P).1 = P.1 ≫ ι := rfl

theorem toA_injective [Mono ι] {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} :
    Function.Injective (toA ι (f := f) (t := t)) := by
  intro P Q h
  apply Subtype.ext
  exact (cancel_mono ι).mp (congrArg Subtype.val h)

theorem toA_comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (P : SchemeHomOver t (ι ≫ f)) :
    toA ι (schemeHomOverComp ψ hψ P) = schemeHomOverComp ψ hψ (toA ι P) :=
  Subtype.ext (Category.assoc _ _ _)

def Good {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (x : SchemeHomOver t f) : Prop :=
  ∃ κ : T ⟶ K, κ ≫ ι = x.1

theorem good_toA {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} (P : SchemeHomOver t (ι ≫ f)) :
    Good ι (toA ι P) := ⟨P.1, rfl⟩

theorem Good.comp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    {x : SchemeHomOver t f} (hx : Good ι x) : Good ι (schemeHomOverComp ψ hψ x) := by
  obtain ⟨κ, hκ⟩ := hx
  exact ⟨ψ ≫ κ, by rw [Category.assoc, hκ]; rfl⟩

noncomputable def lift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {x : SchemeHomOver t f}
    (hx : Good ι x) : SchemeHomOver t (ι ≫ f) :=
  ⟨hx.choose, by rw [← Category.assoc, hx.choose_spec]; exact x.2⟩

theorem toA_lift {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {x : SchemeHomOver t f}
    (hx : Good ι x) : toA ι (lift ι hx) = x :=
  Subtype.ext hx.choose_spec

theorem Good.of_openCover [Mono ι] {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) (𝒰 : T.OpenCover)
    (h : ∀ i, Good ι (schemeHomOverComp (𝒰.f i) rfl x : SchemeHomOver (𝒰.f i ≫ t) f)) :
    Good ι x := by
  choose κ hκ using h
  simp only [schemeHomOverComp_coe] at hκ
  have hcompat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ κ i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ κ j := by
    intro i j
    rw [← cancel_mono ι, Category.assoc, Category.assoc, hκ, hκ, ← Category.assoc, ← Category.assoc,
      pullback.condition]
  refine ⟨Scheme.Cover.glueMorphisms 𝒰 κ hcompat, ?_⟩
  refine Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_
  rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms, hκ]

end Points

section Law

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}
  (G : RelativeGroupLaw R f)

theorem inv_natural {T T' : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (t' : T' ⟶ Spec (CommRingCat.of R)) (ψ : T' ⟶ T) (hψ : ψ ≫ t = t') (x : SchemeHomOver t f) :
    schemeHomOverComp ψ hψ (G.inv t x) = G.inv t' (schemeHomOverComp ψ hψ x) := by
  let := G.pointGroup t'
  have h : schemeHomOverComp ψ hψ (G.inv t x) * schemeHomOverComp ψ hψ x = 1 := by
    show G.mul t' _ _ = G.one t'
    rw [← G.mul_natural t t' ψ hψ, G.inv_mul_cancel, G.one_natural t t' ψ hψ]
  have h' : G.inv t' (schemeHomOverComp ψ hψ x) * schemeHomOverComp ψ hψ x = 1 :=
    G.inv_mul_cancel t' _
  exact mul_right_cancel (h.trans h'.symm)

end Law

section LocIso

variable {S : Type u} [CommRing S] {X : Scheme.{u}} (g : X ⟶ Spec (CommRingCat.of S))

theorem locIsoOnBase_of_iso {M M' : X.Modules} (e : M ≅ M') : LocIsoOnBase g M M' :=
  fun _ => ⟨⊤, trivial, ⟨(Scheme.Modules.pullback _).mapIso e⟩⟩

end LocIso

section Triv

variable (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
  (L : RelativeGroupLaw k f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle k f)
  (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛)

def Triv (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t f) : Prop :=
  LocIsoOnBase (pullback.snd f t)
    ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules))

include hinv in
theorem triv_one (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) :
    Triv k f L 𝓛 R t (L.one t) :=
  locIsoOnBase_pullback_sliceAt_mumfordBundle_one_unit k f L 𝓛 hinv R t

include hc hA hinv in
theorem triv_mul (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (x y : SchemeHomOver t f) (hx : Triv k f L 𝓛 R t x) (hy : Triv k f L 𝓛 R t y) :
    Triv k f L 𝓛 R t (L.mul t x y) := by
  have E := LocIsoOnBase.equivalence (pullback.snd f t)
  refine E.trans (locIsoOnBase_sliceAt_mumfordBundle_mul_tensor k f L hc hA 𝓛 hinv R t x y) ?_
  refine E.trans (LocIsoOnBase.tensor hx hy) ?_
  exact locIsoOnBase_of_iso _ (λ_ (𝟙_ _))

include hc hA hinv in
theorem triv_inv (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k))
    (x : SchemeHomOver t f) (hx : Triv k f L 𝓛 R t x) :
    Triv k f L 𝓛 R t (L.inv t x) := by
  have E := LocIsoOnBase.equivalence (pullback.snd f t)

  refine E.trans (locIsoOnBase_of_iso _ (ρ_ _).symm) ?_
  refine E.trans (LocIsoOnBase.tensor (E.refl _) (E.symm hx)) ?_
  refine E.trans (E.symm (locIsoOnBase_sliceAt_mumfordBundle_mul_tensor k f L hc hA 𝓛 hinv R t
    (L.inv t x) x)) ?_
  rw [L.inv_mul_cancel]
  exact triv_one k f L 𝓛 hinv R t

end Triv

end MumfordBundleKernelGroup
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed.MumfordBundleKernelGroup"

open MumfordBundleKernelGroup in
theorem solution
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (K : Scheme.{0}) (ι : K ⟶ A) (_ : IsClosedImmersion ι) (LK : RelativeGroupLaw k (ι ≫ f)),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t (ι ≫ f)),
        (LK.mul t P Q).1 ≫ ι = (L.mul t ⟨P.1 ≫ ι, by rw [Category.assoc, P.2]⟩ ⟨Q.1 ≫ ι, by rw [Category.assoc, Q.2]⟩).1) ∧
      ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ κ : Spec (CommRingCat.of R) ⟶ K, κ ≫ ι = x.1) ↔
          LocIsoOnBase (pullback.snd f t)
            ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules)) := by
  classical
  obtain ⟨K, ι, hι, hK⟩ :=
    GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isNoetherianRing
      hA L 𝓛 hinv
  have : IsClosedImmersion ι := hι

  have good_mul : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x y : SchemeHomOver t f),
      Good ι x → Good ι y → Good ι (L.mul t x y) := by
    intro T t x y hx hy
    refine Good.of_openCover ι _ T.affineCover fun i => ?_
    rw [L.mul_natural]
    have hx' := (hK _ _ _).mp (hx.comp ι (T.affineCover.f i) rfl)
    have hy' := (hK _ _ _).mp (hy.comp ι (T.affineCover.f i) rfl)
    exact (hK _ _ _).mpr (triv_mul k f L hc hA 𝓛 hinv _ _ _ _ hx' hy')
  have good_one : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)), Good ι (L.one t) := by
    intro T t
    refine Good.of_openCover ι _ T.affineCover fun i => ?_
    rw [L.one_natural]
    exact (hK _ _ _).mpr (triv_one k f L 𝓛 hinv _ _)
  have good_inv : ∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
      Good ι x → Good ι (L.inv t x) := by
    intro T t x hx
    refine Good.of_openCover ι _ T.affineCover fun i => ?_
    rw [inv_natural]
    have hx' := (hK _ _ _).mp (hx.comp ι (T.affineCover.f i) rfl)
    exact (hK _ _ _).mpr (triv_inv k f L hc hA 𝓛 hinv _ _ _ hx')

  let LK : RelativeGroupLaw k (ι ≫ f) :=
    { mul := fun t P Q => lift ι (good_mul t (toA ι P) (toA ι Q) (good_toA ι P) (good_toA ι Q))
      one := fun t => lift ι (good_one t)
      inv := fun t P => lift ι (good_inv t (toA ι P) (good_toA ι P))
      mul_assoc := fun t x y z => toA_injective ι (by simp only [toA_lift, L.mul_assoc])
      one_mul := fun t x => toA_injective ι (by simp only [toA_lift, L.one_mul])
      mul_one := fun t x => toA_injective ι (by simp only [toA_lift, L.mul_one])
      inv_mul_cancel := fun t x => toA_injective ι (by simp only [toA_lift, L.inv_mul_cancel])
      mul_natural := fun t t' ψ hψ x y => toA_injective ι (by
        simp only [toA_lift, toA_comp, L.mul_natural t t' ψ hψ]) }
  refine ⟨K, ι, hι, LK, ?_, hK⟩
  intro T t P Q
  show (toA ι (LK.mul t P Q)).1 = _
  rw [show LK.mul t P Q = lift ι (good_mul t (toA ι P) (toA ι Q) (good_toA ι P) (good_toA ι Q))
    from rfl, toA_lift]
  rfl
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed
end FermatProofs
section


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.Polarisation

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed
    (k : Type) [Field k] [IsAlgClosed k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f) (L : RelativeGroupLaw k f) (hc : L.IsCommutative)
    (𝓛 : A.Modules) (hinv : Scheme.Modules.IsInvertible 𝓛) :
    ∃ (K : Scheme.{0}) (ι : K ⟶ A) (_ : IsClosedImmersion ι) (LK : RelativeGroupLaw k (ι ≫ f)),
      (∀ {T : Scheme.{0}} (t : T ⟶ Spec (CommRingCat.of k)) (P Q : SchemeHomOver t (ι ≫ f)),
        (LK.mul t P Q).1 ≫ ι = (L.mul t ⟨P.1 ≫ ι, by rw [Category.assoc, P.2]⟩ ⟨Q.1 ≫ ι, by rw [Category.assoc, Q.2]⟩).1) ∧
      ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of k)) (x : SchemeHomOver t f),
        (∃ κ : Spec (CommRingCat.of R) ⟶ K, κ ≫ ι = x.1) ↔
          LocIsoOnBase (pullback.snd f t)
            ((Scheme.Modules.pullback (sliceAt f x)).obj (mumfordBundle f L 𝓛)) (𝟙_ ((pullback f t).Modules)) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_isClosedImmersion_relativeGroupLaw_forall_iff_locIsoOnBase_sliceAt_mumfordBundle_of_isAlgClosed.solution
end
