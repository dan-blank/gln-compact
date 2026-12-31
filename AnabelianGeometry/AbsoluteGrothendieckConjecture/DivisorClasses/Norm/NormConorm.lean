import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Norm.Pushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.Degree

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section
variable {k : Type} [Field k] [IsAlgClosed k]
variable {X Z : Cv k}

theorem ps_con_over {k' : Type} [Field k'] [IsAlgClosed k'] {Y : Cv k'} {a : X.F →+* Y.F} (E : Dv k X.F)
    {W : Place k' Y.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F} (ht : IsUnif V t) :
    divisorConorm₂ a E W = ord W (a t) * E V := (((pull_iff_eq_divisorConorm a E _).2 rfl) W).1 V t h ht

theorem ps_con_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom) (E : Dv k X.F) (W : Place k Z.F) :
    divisorConorm₂ (X := X) (Z := Z) σ.toRingHom E W = E (ps_cm σ h W) := by
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.exists_isUnif_thm (ps_cm σ h W)
  have e : W.1.comap σ.toRingHom = (ps_cm σ h W).1 := rfl
  have h1 : ord W (σ.toRingHom t) = 1 := (ps_ord_iso e t).trans (ord_unif _ ht)
  rw [ps_con_over E e ht, h1, one_mul]

theorem ps_map_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom)
    (h' : MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom) (E : Dv k X.F) (W : Place k Z.F) :
    Finsupp.mapDomain (ps_cm σ.symm h') E W = E (ps_cm σ h W) := by
  rw [ps_map_sum _ E W {ps_cm σ h W} fun V => ?_, Finset.sum_singleton]
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    refine Subtype.ext (SetLike.ext fun y => ?_)
    change σ (σ.symm y) ∈ W.1 ↔ _
    rw [RingEquiv.apply_symm_apply]
  · rintro rfl
    refine Subtype.ext (SetLike.ext fun y => ?_)
    change _ ↔ σ.symm (σ y) ∈ V.1
    rw [RingEquiv.symm_apply_apply]

theorem ps_rep_iso {σ : X.F ≃+* Z.F} (h : MapsConstantsToConstants (X := X) (Z := Z) σ.toRingHom)
    (h' : MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom) {x : J X} {E : Dv k X.F} (hx : Rep x E) :
    Rep (pull (X := X) (Z := Z) σ.toRingHom x) (Finsupp.mapDomain (ps_cm σ.symm h') E) := by
  have e : Finsupp.mapDomain (ps_cm σ.symm h') E = divisorConorm₂ (X := X) (Z := Z) σ.toRingHom E :=
    Finsupp.ext fun W => by rw [ps_map_iso h h', ps_con_iso h]
  rw [e]
  exact rep_pull_divisorConorm h hx

omit [IsAlgClosed k] in
theorem ps_cst (a : X.F →ₐ[k] Z.F) : MapsConstantsToConstants (X := X) (Z := Z) a.toRingHom := fun c => ⟨c, a.commutes c⟩

omit [IsAlgClosed k] in
theorem ps_cst_symm {σ : X.F ≃+* Z.F} {τ : k → k} (hτ : Function.Surjective τ) (h : Semi (X := X) (Y := Z) τ σ) :
    MapsConstantsToConstants (X := Z) (Z := X) σ.symm.toRingHom := fun d => by
  obtain ⟨c, rfl⟩ := hτ d
  exact ⟨c, by rw [← h c]; exact σ.symm_apply_apply _⟩

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
