import AbelianVarieties.ThetaFunctions.Chow.Defs

set_option linter.unusedSectionVars false
namespace AnalyticThetaSeries.K

open MvPolynomial
variable {J K : Type} [Finite J] [Finite K] {ι : J → Type} {κ : K → Type}

noncomputable def ScalingPolynomial {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) : MvPolynomial J R :=
  eval₂ (C.comp e) (fun x => X x.1 * C (P x.1 x.2)) m

theorem eval_scalingPolynomial {A R : Type} [CommRing A] [CommRing R] (e : A →+* R)
    (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) (c : J → R) :
    eval c (ScalingPolynomial e P m) = eval₂ e (fun x => c x.1 * P x.1 x.2) m := by
  rw [ScalingPolynomial, eval₂_comp_left]
  congr 1
  · ext; simp
  · funext x; simp

theorem map_scalingPolynomial {A R R' : Type} [CommRing A] [CommRing R] [CommRing R'] (g : R →+* R')
    (e : A →+* R) (P : ∀ j, ι j → R) (m : MvPolynomial (Σ j, ι j) A) :
    MvPolynomial.map g (ScalingPolynomial e P m) = ScalingPolynomial (g.comp e) (fun j i => g (P j i)) m := by
  rw [ScalingPolynomial, eval₂_comp_left, ScalingPolynomial]
  congr 1
  · ext1; simp
  · funext x; simp

theorem vanishesOnMultiples_of_scalingPolynomial {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω}
    (h : ∀ m ∈ S, ScalingPolynomial e P m = 0) : VanishesOnMultiples e S P := fun c m hm => by
  rw [← eval_scalingPolynomial, h m hm, map_zero]

theorem vanishesOnMultiples_iff_scalingPolynomial {A Ω : Type} [CommRing A] [Field Ω] [Infinite Ω] {e : A →+* Ω}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    VanishesOnMultiples e S P ↔ ∀ m ∈ S, ScalingPolynomial e P m = 0 :=
  ⟨fun h m hm => MvPolynomial.funext fun c => by rw [eval_scalingPolynomial, h c m hm, map_zero], vanishesOnMultiples_of_scalingPolynomial⟩

theorem VanishesOnMultiples.red {A R Ω Ω' : Type} [CommRing A] [CommRing R] [Field Ω] [Infinite Ω] [Field Ω']
    {f : R →+* Ω} (hf : Function.Injective f) (g : R →+* Ω') {e : A →+* R}
    {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → R}
    (h : VanishesOnMultiples (f.comp e) S fun j i => f (P j i)) : VanishesOnMultiples (g.comp e) S fun j i => g (P j i) :=
  vanishesOnMultiples_of_scalingPolynomial fun m hm => by
    have := vanishesOnMultiples_iff_scalingPolynomial.1 h m hm
    rw [← map_scalingPolynomial, map_eq_zero_iff _ (map_injective f hf)] at this
    rw [← map_scalingPolynomial, this, map_zero]

theorem VanishesOnMultiples.map {A Ω Ω' : Type} [CommRing A] [Field Ω] [Infinite Ω] [Field Ω'] (f : Ω →+* Ω')
    {e : A →+* Ω} {S : Finset (MvPolynomial (Σ j, ι j) A)} {P : ∀ j, ι j → Ω} :
    VanishesOnMultiples (f.comp e) S (fun j i => f (P j i)) ↔ VanishesOnMultiples e S P :=
  have := Infinite.of_injective f f.injective
  ⟨fun h => h.red f.injective (RingHom.id Ω),
    fun h => VanishesOnMultiples.red (f := RingHom.id Ω) Function.injective_id f h⟩

end AnalyticThetaSeries.K
