import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MumfordBundle.StabilizerIffSliceTrivialCommRing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cyclotomic.FiniteEtaleAdjoinRoot
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.Cyclotomic.OneSubRootPowUnit
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.CommutatorPairingNondegenerate
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.LevelLiftsOfCommutatorPairing
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.ThetaGroup.SchrodingerFrameOfLevelLifts
import AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.TorsionSubschemes.JacobianTorsionPointsLocalCombination
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_pi_of_forall_exists_levelLifts


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_pi_of_forall_exists_levelLifts.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_pi_of_forall_exists_levelLifts.AlgebraicGeometry.Polarisation"
open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul Scheme.Modules.pullback Scheme.Hom Scheme.Modules.Hom Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Hom.comp_appTop Scheme.Modules.pullbackCongr Spec.map_id Scheme.Modules Scheme.Modules.pullbackComp Scheme.ΓSpecIso PolarisedAbelianScheme Scheme.Modules.pullbackLocalSection Scheme.Modules.pullbackLocalSection_smul existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "ThetaPt.mul_pt ThetaPt.ofUnit ThetaPt.ofScalar ThetaPt.ofScalar_pt ThetaPt baseScalar ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback ThetaPt.mul_act ThetaPt.ofScalar_act"
namespace TA
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {R R' : Type} [CommRing R] [CommRing R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
  (ψ : R →+* R') (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')

def b : pullback f t' ⟶ pullback f t :=
  pullback.lift (pullback.fst f t' ≫ 𝟙 A) (pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by
    rw [Category.assoc, Category.id_comp, pullback.condition, Category.assoc, hr])

theorem b_fst : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' ≫ 𝟙 A := pullback.lift_fst _ _ _

theorem b_fst' : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' := by rw [b_fst, Category.comp_id]

theorem b_snd : b f t t' ψ hr ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_snd _ _ _

def c : (Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛 :=
  (Scheme.Modules.pullbackComp (b f t t' ψ hr) _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (b_fst' f t t' ψ hr)).app 𝓛

end AlgebraicGeometry.Polarisation.TA

namespace TN
namespace B4

section PiRing

variable {P : Type} [Fintype P] [DecidableEq P] (Rp : P → Type) [∀ p, CommRing (Rp p)]

def stdIdem (p : P) : (∀ q, Rp q) := Pi.single p 1

theorem stdIdem_same (p : P) : stdIdem Rp p p = 1 := Pi.single_eq_same _ _

theorem stdIdem_ne {p q : P} (h : q ≠ p) : stdIdem Rp p q = 0 := Pi.single_eq_of_ne h _

theorem stdIdem_mul_apply (p : P) (x : ∀ q, Rp q) (q : P) :
    (stdIdem Rp p * x) q = if q = p then x q else 0 := by
  rw [Pi.mul_apply]
  by_cases hq : q = p
  · subst hq; rw [stdIdem_same, one_mul, ite_eq_left rfl]
  · rw [stdIdem_ne Rp hq, zero_mul, ite_eq_right hq]

theorem isIdempotentElem_stdIdem (p : P) : IsIdempotentElem (stdIdem Rp p) := by
  change stdIdem Rp p * stdIdem Rp p = stdIdem Rp p
  funext q
  rw [stdIdem_mul_apply]
  by_cases hq : q = p
  · rw [ite_eq_left hq]
  · rw [ite_eq_right hq, stdIdem_ne Rp hq]

theorem sum_stdIdem : ∑ p, stdIdem Rp p = 1 := by
  funext q
  rw [Finset.sum_apply, Finset.sum_eq_single q]
  · rw [stdIdem_same]; rfl
  · intro p _ hp; exact stdIdem_ne Rp (Ne.symm hp)
  · intro h; exact absurd (Finset.mem_univ q) h

theorem stdIdem_mul_stdIdem (p p' : P) (h : p ≠ p') : stdIdem Rp p * stdIdem Rp p' = 0 := by
  funext q
  rw [stdIdem_mul_apply, Pi.zero_apply]
  by_cases hq : q = p
  · rw [ite_eq_left hq]; subst hq; exact stdIdem_ne Rp h
  · rw [ite_eq_right hq]

theorem eval_stdIdem_pow (p : P) (x : ∀ q, Rp q) : (stdIdem Rp p * x) p = x p := by
  rw [stdIdem_mul_apply, ite_eq_left rfl]

theorem isLocalization_eval (p : P) :
    letI : Algebra (∀ q, Rp q) (Rp p) := (Pi.evalRingHom Rp p).toAlgebra
    IsLocalization.Away (stdIdem Rp p) (Rp p) := by
  let : Algebra (∀ q, Rp q) (Rp p) := (Pi.evalRingHom Rp p).toAlgebra
  refine IsLocalization.away_of_isIdempotentElem_of_mul (isIdempotentElem_stdIdem Rp p) (fun x y => ?_)
    (fun y => ⟨Pi.single p y, by change (Pi.single p y : ∀ q, Rp q) p = y; simp⟩)
  change x p = y p ↔ stdIdem Rp p * x = stdIdem Rp p * y
  constructor
  · intro h
    funext q
    rw [stdIdem_mul_apply, stdIdem_mul_apply]
    by_cases hq : q = p
    · subst hq; rw [ite_eq_left rfl, ite_eq_left rfl, h]
    · rw [ite_eq_right hq, ite_eq_right hq]
  · intro h
    have := congrFun h p
    rwa [eval_stdIdem_pow, eval_stdIdem_pow] at this

end PiRing

theorem exists_ringHom_factor_to_away {P : Type} [Fintype P] [DecidableEq P] (Rp : P → Type) [∀ p, CommRing (Rp p)] (p : P) :
    ∃ ψ : Rp p →+* Localization.Away (stdIdem Rp p),
      ∀ a : (∀ q, Rp q), ψ (a p) = algebraMap (∀ q, Rp q) (Localization.Away (stdIdem Rp p)) a := by
  let : Algebra (∀ q, Rp q) (Rp p) := (Pi.evalRingHom Rp p).toAlgebra
  have := isLocalization_eval Rp p
  refine ⟨(IsLocalization.algEquiv (Submonoid.powers (stdIdem Rp p)) (Rp p) (Localization.Away (stdIdem Rp p))).toRingHom,
    fun a => ?_⟩
  have : a p = algebraMap (∀ q, Rp q) (Rp p) a := rfl
  rw [this]
  exact (IsLocalization.algEquiv (Submonoid.powers (stdIdem Rp p)) (Rp p) (Localization.Away (stdIdem Rp p))).commutes a

section Chart
variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (𝓛 : A.Modules)
  {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
  (b : pullback f t' ⟶ pullback f t)
  (hb₂ : b ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
  (c : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛)

include hb₂ in
theorem app_baseScalar (r : R) : b.app ⊤ (baseScalar f t r) = baseScalar f t' (algebraMap R R' r) := by
  have nat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R R'))
  have h2 : (Spec.map (CommRingCat.ofHom (algebraMap R R'))).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
      (Scheme.ΓSpecIso (CommRingCat.of R')).inv (algebraMap R R' r) := by
    have e1 := CommRingCat.comp_apply (Scheme.ΓSpecIso (CommRingCat.of R)).inv
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))).appTop r
    have e2 := CommRingCat.comp_apply (CommRingCat.ofHom (algebraMap R R')) (Scheme.ΓSpecIso (CommRingCat.of R')).inv r
    rw [← nat] at e1
    rw [← e1, e2]
    rfl
  change ((pullback.snd f t).appTop ≫ b.appTop) ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) =
    (pullback.snd f t').appTop ((Scheme.ΓSpecIso (CommRingCat.of R')).inv (algebraMap R R' r))
  rw [← Scheme.Hom.comp_appTop, hb₂, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2]

include hb₂ in
theorem chart_smul (r : R) (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)) :
    c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b (baseScalar f t r • s) :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) =
      baseScalar f t' (algebraMap R R' r) • c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection b s :
        Γ((Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)) := by
  rw [Scheme.Modules.pullbackLocalSection_smul]
  erw [Scheme.Modules.Hom.app_smul]
  rw [app_baseScalar f t t' b hb₂]

end Chart

end TN.B4

end

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow.AlgebraicGeometry.Polarisation (TA.hmul_id TA.hr' TA.isPullback_id)
open TN.B4 in
set_option maxHeartbeats 6400000 in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_pi_of_forall_exists_levelLifts
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {m : ℕ} (Rp : Fin m → Type) [∀ p, CommRing (Rp p)] (φ : ∀ p, S →+* Rp p) (ζ : ∀ p, (Rp p)ˣ)
    (hL : ∀ p : Fin m,
      ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (φ p))))
        (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (φ p)))),
        lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
        dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
        (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
          dualLift c * lift h = ThetaPt.ofScalar (ζ p ^ (c h).val) * (lift h * dualLift c))) :
    ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (RingHom.pi φ))))
        (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (RingHom.pi φ)))),
        lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
        dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
        (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
          dualLift c * lift h = ThetaPt.ofScalar (MulEquiv.piUnits.symm ζ ^ (c h).val) * (lift h * dualLift c)) := by
  classical

  set t : Spec (CommRingCat.of ((p : Fin m) → Rp p)) ⟶ Spec (CommRingCat.of S) :=
    Spec.map (CommRingCat.ofHom (RingHom.pi φ)) with ht
  let ε : Fin m → ((p : Fin m) → Rp p) := stdIdem Rp
  have hε : ∀ j, IsIdempotentElem (ε j) := isIdempotentElem_stdIdem Rp
  have hsum : ∑ j, ε j = 1 := sum_stdIdem Rp
  have horth : ∀ j l, j ≠ l → ε j * ε l = 0 := fun j l h => stdIdem_mul_stdIdem Rp j l h

  have hψ := fun p => exists_ringHom_factor_to_away Rp p
  choose ψ hψ using hψ
  have hψcomp : ∀ p, (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε p))).comp (RingHom.pi φ) = (ψ p).comp (φ p) := by
    intro p; ext s; show algebraMap _ _ (RingHom.pi φ s) = ψ p (φ p s); rw [← hψ]; rfl
  have hr : ∀ p, Spec.map (CommRingCat.ofHom (ψ p)) ≫ Spec.map (CommRingCat.ofHom (φ p)) =
      Spec.map (CommRingCat.ofHom (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε p)))) ≫ t := by
    intro p
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hψcomp]

  obtain ⟨b, hb₁, hb₂, c, -⟩ : ∃ (b : ∀ j, pullback u.f (Spec.map (CommRingCat.ofHom (algebraMap ((q : Fin m) → Rp q)
        (Localization.Away (ε j)))) ≫ t) ⟶ pullback u.f t)
      (_ : ∀ j, b j ≫ pullback.fst u.f t = pullback.fst u.f _)
      (_ : ∀ j, b j ≫ pullback.snd u.f t = pullback.snd u.f _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε j)))))
      (c : ∀ j, (Scheme.Modules.pullback (b j)).obj ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) ≅
        (Scheme.Modules.pullback (pullback.fst u.f _)).obj u.pol), True :=
    ⟨fun j => TA.b u.f t _ _ rfl, fun j => TA.b_fst' u.f t _ _ rfl, fun j => TA.b_snd u.f t _ _ rfl,
      fun j => TA.c u.f u.pol t _ _ rfl, trivial⟩
  obtain ⟨bb, hbb₁, hbb₂, cc, -⟩ : ∃ (bb : ∀ p, pullback u.f (Spec.map (CommRingCat.ofHom (algebraMap ((q : Fin m) → Rp q)
        (Localization.Away (ε p)))) ≫ t) ⟶ pullback u.f (Spec.map (CommRingCat.ofHom (φ p))))
      (_ : ∀ p, bb p ≫ pullback.fst u.f _ = pullback.fst u.f _)
      (_ : ∀ p, bb p ≫ pullback.snd u.f _ = pullback.snd u.f _ ≫ Spec.map (CommRingCat.ofHom (ψ p)))
      (cc : ∀ p, (Scheme.Modules.pullback (bb p)).obj ((Scheme.Modules.pullback (pullback.fst u.f
          (Spec.map (CommRingCat.ofHom (φ p))))).obj u.pol) ≅
        (Scheme.Modules.pullback (pullback.fst u.f _)).obj u.pol), True :=
    ⟨fun p => TA.b u.f _ _ (ψ p) (hr p), fun p => TA.b_fst' u.f _ _ (ψ p) (hr p), fun p => TA.b_snd u.f _ _ (ψ p) (hr p),
      fun p => TA.c u.f u.pol _ _ (ψ p) (hr p), trivial⟩

  have glue := fun θ' => ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one u.f u.L u.pol t ε hε hsum horth
    b hb₁ hb₂ c θ'
  choose G hGpt hGact hGuniq using glue

  have trans := fun p => ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback (RingHom.id S) u.L u.L (𝟙 u.A)
    (TA.isPullback_id u.f) (fun t'' x y => TA.hmul_id u.f u.L t'' x y) u.pol u.pol (Spec.map (CommRingCat.ofHom (φ p))) _
    (ψ p) (TA.hr' _ _ _ (hr p)) (bb p) (by rw [hbb₁, Category.comp_id]) (hbb₂ p) (cc p)
  choose β hβpt hβact hβsc hβu using trans

  have G_mul : ∀ θ' θ'', G (θ' * θ'') = G θ' * G θ'' := by
    intro θ' θ''
    apply PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u t
    · apply Subtype.ext
      refine (existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal ε hε hsum horth
        (fun j => ((θ' * θ'') j).pt.1)).unique (fun j => (hGpt (θ' * θ'') j).symm) (fun j => ?_)
      rw [ThetaPt.mul_pt, Pi.mul_apply, ThetaPt.mul_pt, ← GoodReductionJacobian.schemeHomOverComp_coe _ rfl (u.L.mul t _ _),
        u.L.mul_natural t _ _ rfl]
      congr 2 <;> exact Subtype.ext (by rw [GoodReductionJacobian.schemeHomOverComp_coe]; exact (hGpt _ j).symm)
    · intro s
      rw [ThetaPt.mul_act]
      apply hGuniq (θ' * θ'') s
      intro j
      rw [Pi.mul_apply, ThetaPt.mul_act, hGact θ'' j s, hGact θ' j]
  have G_one : G 1 = 1 := by
    have h := G_mul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one (G 1)).symm)

  have G_scalar : ∀ v : ((p : Fin m) → Rp p)ˣ,
      G (fun j => ThetaPt.ofScalar (Units.map (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε j)) : _ →* _) v)) =
        ThetaPt.ofScalar v := by
    intro v
    set fam : ∀ j, ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap ((q : Fin m) → Rp q)
        (Localization.Away (ε j)))) ≫ t) :=
      fun j => ThetaPt.ofScalar (Units.map (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε j)) : _ →* _) v) with hfam
    apply PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u t
    · apply Subtype.ext
      refine (existsUnique_specMap_algebraMap_away_comp_eq_of_sum_eq_one_of_orthogonal ε hε hsum horth
        (fun j => (fam j).pt.1)).unique (fun j => (hGpt fam j).symm) (fun j => ?_)
      rw [ThetaPt.ofScalar_pt, ← GoodReductionJacobian.schemeHomOverComp_coe _ rfl (u.L.one t), u.L.one_natural t _ _ rfl]
      show (u.L.one _).1 = (ThetaPt.ofScalar _ : ThetaPt u.f u.L u.pol _).pt.1
      rw [ThetaPt.ofScalar_pt]
    · intro s
      rw [ThetaPt.ofScalar_act]
      apply hGuniq fam s
      intro j
      show (ThetaPt.ofScalar _ : ThetaPt u.f u.L u.pol _).act _ = _
      rw [ThetaPt.ofScalar_act, Units.coe_map, MonoidHom.coe_coe, chart_smul u.f u.pol t _ (b j) (hb₂ j) (c j)]

  choose lf dl hl0 hlmul hd0 hdmul hHeis using hL
  refine ⟨fun h => G (fun p => β p (lf p h)), fun c' => G (fun p => β p (dl p c')), ?_, ?_, ?_, ?_, ?_⟩
  · show G (fun p => β p (lf p 0)) = 1
    rw [← G_one]; congr 1; funext p; rw [hl0, map_one]; rfl
  · intro h h'
    show G (fun p => β p (lf p (h + h'))) = G (fun p => β p (lf p h)) * G (fun p => β p (lf p h'))
    rw [← G_mul]; congr 1; funext p; rw [hlmul, map_mul]; rfl
  · show G (fun p => β p (dl p 0)) = 1
    rw [← G_one]; congr 1; funext p; rw [hd0, map_one]; rfl
  · intro c₁ c₂
    show G (fun p => β p (dl p (c₁ + c₂))) = G (fun p => β p (dl p c₁)) * G (fun p => β p (dl p c₂))
    rw [← G_mul]; congr 1; funext p; rw [hdmul, map_mul]; rfl
  · intro c' h
    show G (fun p => β p (dl p c')) * G (fun p => β p (lf p h)) =
      ThetaPt.ofScalar (MulEquiv.piUnits.symm ζ ^ (c' h).val) * (G (fun p => β p (lf p h)) * G (fun p => β p (dl p c')))
    have key : (fun p => β p (dl p c')) * (fun p => β p (lf p h)) =
        (fun j => ThetaPt.ofScalar (Units.map (algebraMap ((q : Fin m) → Rp q) (Localization.Away (ε j)) : _ →* _)
          (MulEquiv.piUnits.symm ζ ^ (c' h).val))) * ((fun p => β p (lf p h)) * (fun p => β p (dl p c'))) := by
      funext p
      simp only [Pi.mul_apply]
      rw [← map_mul, hHeis, map_mul, map_mul, hβsc]
      congr 2
      ext
      simp only [Units.coe_map, MonoidHom.coe_coe, Units.val_pow_eq_pow_val, map_pow]
      rw [← hψ p]
      rfl
    rw [← G_mul, key, G_mul, G_mul, G_scalar]
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_pi_of_forall_exists_levelLifts
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_cover_thetaPt_pt_eq_of_memKernel


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

namespace ThetaKer

open AlgebraicGeometry.Scheme.Modules

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_cover_comp_eq_comp_finComb_of_nsmul_eq_one_of_etale.Exhaust (exists_finset_span_eq_top)
theorem exists_cover_of_locallyIsoOver {X : Scheme.{0}} {R : Type} [CommRing R] (q : X ⟶ Spec (CommRingCat.of R))
    (M M' : X.Modules) (h : Scheme.Modules.LocallyIsoOver q M M') :
    ∃ (m : ℕ) (r : Fin m → R), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ U : (Spec (CommRingCat.of R)).Opens,
      (∀ x : Spec (CommRingCat.of R), r j ∉ x.asIdeal → x ∈ U) ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M') := by
  classical
  have hbasic : ∀ τ : Spec (CommRingCat.of R), ∃ (U : (Spec (CommRingCat.of R)).Opens) (r : R),
      r ∉ τ.asIdeal ∧ (∀ x : Spec (CommRingCat.of R), r ∉ x.asIdeal → x ∈ U) ∧
      Nonempty ((Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M') := by
    intro τ
    obtain ⟨U, hτU, hiso⟩ := h τ
    obtain ⟨V, ⟨r, rfl⟩, hV, hVU⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens) hτU
    exact ⟨U, r, hV, fun x hx => hVU hx, hiso⟩
  choose Uτ rτ hrτ hrU hisoτ using hbasic
  obtain ⟨T, hT, hTtop⟩ := exists_finset_span_eq_top rτ hrτ
  have hpre : ∀ j : Fin T.card, ∃ τ, rτ τ = (T.equivFin.symm j).1 := fun j => hT (T.equivFin.symm j).2
  choose τj hτj using hpre
  refine ⟨T.card, fun j => (T.equivFin.symm j).1, ?_, fun j => ⟨Uτ (τj j), fun x hx => hrU (τj j) x (by rw [hτj j]; exact hx), hisoτ (τj j)⟩⟩
  have : Set.range (fun j : Fin T.card => (T.equivFin.symm j).1) = (↑T : Set R) := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩; exact (T.equivFin.symm j).2
    · intro hx; exact ⟨T.equivFin ⟨x, hx⟩, by simp⟩
  rw [this, hTtop]

theorem nonempty_iso_pullback_of_forall_mem {X Y T : Scheme.{0}} (q : X ⟶ T) (U : T.Opens) {M M' : X.Modules}
    (e : (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M ≅ (Scheme.Modules.pullback (q ⁻¹ᵁ U).ι).obj M')
    (g : Y ⟶ X) (hg : ∀ y : Y, q.base (g.base y) ∈ U) :
    Nonempty ((Scheme.Modules.pullback g).obj M ≅ (Scheme.Modules.pullback g).obj M') := by
  have hsub : Set.range g.base ⊆ Set.range (q ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    exact hg y
  let g' := IsOpenImmersion.lift (q ⁻¹ᵁ U).ι g hsub
  have hg' : g' ≫ (q ⁻¹ᵁ U).ι = g := IsOpenImmersion.lift_fac _ _ _
  exact ⟨((pullbackCongr hg').app M).symm ≪≫ ((pullbackComp g' (q ⁻¹ᵁ U).ι).app M).symm ≪≫
    (Scheme.Modules.pullback g').mapIso e ≪≫ (pullbackComp g' (q ⁻¹ᵁ U).ι).app M' ≪≫ (pullbackCongr hg').app M'⟩

end ThetaKer

open FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_cover_comp_eq_comp_finComb_of_nsmul_eq_one_of_etale.Exhaust (not_mem_specMap_away)
open ThetaKer AlgebraicGeometry.Scheme.Modules in
theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_thetaPt_pt_eq_of_memKernel
    {g d n : ℕ} {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    (y : SchemeHomOver t u.f) (hy : Polarisation.MemKernel u.f u.L u.pol t y) :
    ∃ (m : ℕ) (r : Fin m → R), Ideal.span (Set.range r) = ⊤ ∧
      ∀ j : Fin m, ∃ θ : ThetaPt u.f u.L u.pol
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r j)))) ≫ t),
        (θ.pt).1 = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r j)))) ≫ y.1 := by
  classical
  have hstab : Scheme.Modules.LocallyIsoOver (pullback.snd u.f t)
      ((Scheme.Modules.pullback (u.L.mulRight t y)).obj u.pol) ((Scheme.Modules.pullback (pullback.fst u.f t)).obj u.pol) :=
    (AlgebraicGeometry.Polarisation.isInStabilizer_iff_locIsoOnBase_pullback_sliceAt_mumfordBundle_unit_of_commRing
      S u.f u.L u.pol u.pol_isInvertible R t y).mpr hy
  obtain ⟨m, r, hspan, hU⟩ := exists_cover_of_locallyIsoOver _ _ _ hstab
  refine ⟨m, r, hspan, fun j => ?_⟩
  obtain ⟨U, hrU, ⟨e⟩⟩ := hU j

  let loc := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r j))))
  let tr := loc ≫ t
  let yr : SchemeHomOver tr u.f := schemeHomOverComp loc rfl y
  let φ : pullback u.f tr ⟶ pullback u.f t :=
    pullback.lift (pullback.fst u.f tr) (pullback.snd u.f tr ≫ loc) (by rw [pullback.condition, Category.assoc])
  have hφ1 : φ ≫ pullback.fst u.f t = pullback.fst u.f tr := pullback.lift_fst _ _ _
  have hφ2 : φ ≫ pullback.snd u.f t = pullback.snd u.f tr ≫ loc := pullback.lift_snd _ _ _
  have hφU : ∀ a : ↥(pullback u.f tr), (pullback.snd u.f t).base (φ.base a) ∈ U := by
    intro a
    have : a ∈ (φ ≫ pullback.snd u.f t) ⁻¹ᵁ U := by
      rw [hφ2]
      exact hrU _ (not_mem_specMap_away (r j) _)
    exact this
  obtain ⟨E1⟩ := nonempty_iso_pullback_of_forall_mem (pullback.snd u.f t) U e φ hφU

  have hφt : φ ≫ (pullback.snd u.f t ≫ t) = pullback.snd u.f tr ≫ tr := by
    rw [← Category.assoc, hφ2, Category.assoc]
  have hmr : u.L.mulRight tr yr = φ ≫ u.L.mulRight t y := by
    have hnat := u.L.mul_natural (pullback.snd u.f t ≫ t) (pullback.snd u.f tr ≫ tr) φ hφt (u.L.fstPoint t) (u.L.sndPoint t y)
    have h1 : schemeHomOverComp φ hφt (u.L.fstPoint t) = u.L.fstPoint tr := Subtype.ext hφ1
    have h2 : schemeHomOverComp φ hφt (u.L.sndPoint t y) = u.L.sndPoint tr yr :=
      Subtype.ext (by
        show φ ≫ pullback.snd u.f t ≫ y.1 = pullback.snd u.f tr ≫ (loc ≫ y.1)
        rw [← Category.assoc, hφ2, Category.assoc])
    rw [h1, h2] at hnat
    exact (congrArg Subtype.val hnat).symm
  have htrans : translate u.f u.L tr yr ≫ pullback.fst u.f tr = u.L.mulRight tr yr := pullback.lift_fst _ _ _

  refine ⟨⟨yr, ?_⟩, rfl⟩
  exact (pullbackComp (translate u.f u.L tr yr) (pullback.fst u.f tr)).app u.pol ≪≫
    (pullbackCongr (htrans.trans hmr)).app u.pol ≪≫
    ((pullbackComp φ (u.L.mulRight t y)).app u.pol).symm ≪≫ E1 ≪≫
    (pullbackComp φ (pullback.fst u.f t)).app u.pol ≪≫ (pullbackCongr hφ1).app u.pol
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_cover_thetaPt_pt_eq_of_memKernel
end FermatProofs
namespace FermatProofs.S_CompleteOrthogonalIdempotents_exists_forall_mul_eq_mul_pow_val_of_pow_eq_one_of_isUnit_one_sub_pow


open scoped BigOperators

namespace TN
namespace Disc

section COI
variable {R : Type*} [CommRing R]

theorem completeOrthogonalIdempotents_pi {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (F : ι → κ → R)
    (hF : ∀ i, CompleteOrthogonalIdempotents (F i)) :
    CompleteOrthogonalIdempotents (fun p : ι → κ => ∏ i, F i (p i)) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  constructor
  · intro p q hpq
    obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
      by_contra hc; push Not at hc; exact hpq (funext hc)
    show (∏ i, F i (p i)) * (∏ i, F i (q i)) = 0
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_zero (Finset.mem_univ i) ((hF i).ortho hi)
  · show ∑ p : ι → κ, ∏ i, F i (p i) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hF i).complete

theorem pi_mul_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (F : ι → κ → R)
    (hF : ∀ i, CompleteOrthogonalIdempotents (F i)) (p : ι → κ) (i : ι) :
    (∏ i, F i (p i)) * F i (p i) = ∏ i, F i (p i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_right_comm, (hF i).idem _ |>.eq]

end COI

section Cyc
variable {R : Type*} [CommRing R] {N : ℕ} (ζ : R)

theorem pow_val_eq (hζ : ζ ^ (N + 1) = 1) (m : ℕ) : ζ ^ (m % (N + 1)) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m (N + 1), pow_add, pow_mul, hζ, one_pow, mul_one]

theorem pow_val_add (hζ : ζ ^ (N + 1) = 1) (a b : ZMod (N + 1)) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, pow_val_eq ζ hζ, pow_add]

theorem eq_of_pow_val_mul_eq (hζ : ζ ^ (N + 1) = 1) (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (a b : ZMod (N + 1)) (ε : R) (hε : ε ≠ 0) (h : ε * ζ ^ a.val = ε * ζ ^ b.val) : a = b := by
  by_contra hab
  have hva := ZMod.val_lt a
  have hvb := ZMod.val_lt b
  have hne : a.val ≠ b.val := fun hv => hab (ZMod.val_injective _ hv)
  have hζunit : IsUnit ζ := IsUnit.of_pow_eq_one hζ (Nat.succ_ne_zero N)
  have key : ∀ (x y : ℕ), x < y → y < N + 1 → ε * ζ ^ x = ε * ζ ^ y → False := by
    intro x y hxy hy hxy'
    have hu : IsUnit (1 - ζ ^ (y - x)) := hζu _ (Nat.sub_pos_of_lt hxy) (by omega)
    have h0 : ε * (ζ ^ x * (1 - ζ ^ (y - x))) = 0 := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hxy.le, mul_sub, hxy', sub_self]
    exact hε (((hζunit.pow x).mul hu).mul_left_eq_zero.mp h0)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key _ _ hlt hvb h
  · exact key _ _ hgt hva h.symm

end Cyc

end TN.Disc

namespace TN
namespace Disc

theorem main {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] (N : ℕ)
    {R : Type*} [CommRing R] (hd : IsUnit ((N + 1 : ℕ) : R)) (ζ : R) (hζ : ζ ^ (N + 1) = 1)
    (hζu : ∀ j : ℕ, 0 < j → j < N + 1 → IsUnit (1 - ζ ^ j))
    (e : K → K → Rˣ) (hed : ∀ k k' : K, e k k' ^ (N + 1) = 1)
    (he₁ : ∀ k₁ k₂ k' : K, e (k₁ + k₂) k' = e k₁ k' * e k₂ k') (he₂ : ∀ k k₁ k₂ : K, e k (k₁ + k₂) = e k k₁ * e k k₂)
    (hee : ∀ k : K, e k k = 1) :
    ∃ ε : (K → K → ZMod (N + 1)) → R, CompleteOrthogonalIdempotents ε ∧
      (∀ (B : K → K → ZMod (N + 1)) (k k' : K), ε B * (e k k' : R) = ε B * ζ ^ (B k k').val) ∧
      (∀ B : K → K → ZMod (N + 1), ε B ≠ 0 →
        (∀ k₁ k₂ k' : K, B (k₁ + k₂) k' = B k₁ k' + B k₂ k') ∧ (∀ k k₁ k₂ : K, B k (k₁ + k₂) = B k k₁ + B k k₂) ∧
        (∀ k : K, B k k = 0)) := by
  classical

  have hu : ∀ q : K × K, ((e q.1 q.2 : Rˣ) : R) ^ (N + 1) = 1 := fun q => by
    rw [← Units.val_pow_eq_pow_val, hed, Units.val_one]
  choose f hf hfu using fun q : K × K =>
    exists_completeOrthogonalIdempotents_mul_eq_pow_mul_of_pow_eq_one_of_forall_isUnit_one_sub_pow R N hd ζ hζ hζu _ (hu q)

  let E : (K × K → ZMod (N + 1)) → R := fun p => ∏ q, f q (p q)
  have hE : CompleteOrthogonalIdempotents E := completeOrthogonalIdempotents_pi f hf
  have hv : ∀ x : ZMod (N + 1), x.val = Fin.val x := fun x => rfl
  have hEe : ∀ (p : K × K → ZMod (N + 1)) (q : K × K), E p * (e q.1 q.2 : R) = E p * ζ ^ (p q).val := by
    intro p q
    rw [hv]
    calc E p * (e q.1 q.2 : R) = (∏ q, f q (p q)) * f q (p q) * (e q.1 q.2 : R) := by rw [pi_mul_apply f hf p q]
      _ = (∏ q, f q (p q)) * ((e q.1 q.2 : R) * f q (p q)) := by ring
      _ = (∏ q, f q (p q)) * (ζ ^ Fin.val (p q) * f q (p q)) := by rw [hfu q (p q)]
      _ = (∏ q, f q (p q)) * f q (p q) * ζ ^ Fin.val (p q) := by ring
      _ = E p * ζ ^ Fin.val (p q) := by rw [pi_mul_apply f hf p q]

  let cur : (K × K → ZMod (N + 1)) ≃ (K → K → ZMod (N + 1)) := Equiv.curry K K (ZMod (N + 1))
  refine ⟨E ∘ cur.symm, (CompleteOrthogonalIdempotents.equiv cur.symm).mpr hE, ?_, ?_⟩
  · intro B k k'
    exact hEe (cur.symm B) (k, k')
  · intro B hB
    have hB' : ∀ k k', (E ∘ cur.symm) B * (e k k' : R) = (E ∘ cur.symm) B * ζ ^ (B k k').val :=
      fun k k' => hEe (cur.symm B) (k, k')
    refine ⟨fun k₁ k₂ k' => ?_, fun k k₁ k₂ => ?_, fun k => ?_⟩
    · apply eq_of_pow_val_mul_eq ζ hζ hζu _ _ _ hB
      rw [← hB', he₁, Units.val_mul, ← mul_assoc, hB', mul_right_comm, hB', pow_val_add ζ hζ]; ring
    · apply eq_of_pow_val_mul_eq ζ hζ hζu _ _ _ hB
      rw [← hB', he₂, Units.val_mul, ← mul_assoc, hB', mul_right_comm, hB', pow_val_add ζ hζ]; ring
    · apply eq_of_pow_val_mul_eq ζ hζ hζu _ _ _ hB
      rw [← hB', hee, Units.val_one, mul_one, ZMod.val_zero, pow_zero, mul_one]

end TN.Disc

theorem _root_.CompleteOrthogonalIdempotents.exists_forall_mul_eq_mul_pow_val_of_pow_eq_one_of_isUnit_one_sub_pow
    {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] {d : ℕ} [NeZero d]
    {R : Type*} [CommRing R] (hd : IsUnit ((d : ℕ) : R)) (ζ : R) (hζ : ζ ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ζ ^ j))
    (e : K → K → Rˣ) (hed : ∀ k k' : K, e k k' ^ d = 1)
    (he₁ : ∀ k₁ k₂ k' : K, e (k₁ + k₂) k' = e k₁ k' * e k₂ k') (he₂ : ∀ k k₁ k₂ : K, e k (k₁ + k₂) = e k k₁ * e k k₂)
    (hee : ∀ k : K, e k k = 1) :
    ∃ ε : (K → K → ZMod d) → R, CompleteOrthogonalIdempotents ε ∧
      (∀ (B : K → K → ZMod d) (k k' : K), ε B * (e k k' : R) = ε B * ζ ^ (B k k').val) ∧
      (∀ B : K → K → ZMod d, ε B ≠ 0 →
        (∀ k₁ k₂ k' : K, B (k₁ + k₂) k' = B k₁ k' + B k₂ k') ∧ (∀ k k₁ k₂ : K, B k (k₁ + k₂) = B k k₁ + B k k₂) ∧
        (∀ k : K, B k k = 0)) := by
  obtain ⟨N, rfl⟩ : ∃ N, d = N + 1 := ⟨d - 1, by have := NeZero.ne d; omega⟩
  exact TN.Disc.main N hd ζ hζ hζu e hed he₁ he₂ hee
end S_CompleteOrthogonalIdempotents_exists_forall_mul_eq_mul_pow_val_of_pow_eq_one_of_isUnit_one_sub_pow
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_rootedSymmetricOfType


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_rootedSymmetricOfType.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_rootedSymmetricOfType.AlgebraicGeometry.Polarisation"
open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective Scheme.Modules.pullback Spec Spec.map Scheme Flat Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules Scheme.Modules.pullbackComp Polarisation.MemKernel PolarisedAbelianScheme.RootedSymmetricOfType PolarisedAbelianScheme Scheme.Modules.pullbackLocalSection PolarisedAbelianScheme.exists_levelLifts_pi_of_forall_exists_levelLifts PolarisedAbelianScheme.exists_cover_thetaPt_pt_eq_of_memKernel PolarisedAbelianScheme.exists_commutatorPairing_of_thetaPt PolarisedAbelianScheme.forall_eq_zero_of_commutatorPairing_of_rootedSymmetricOfType PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq PolarisedAbelianScheme.exists_levelLifts_of_commutatorPairing_eq_pow"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "ThetaPt.mul_pt ThetaPt.ofUnit ThetaPt.ofScalar ThetaPt.ofScalar_pt ThetaPt baseScalar ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback ThetaPt.mul_act ThetaPt.ofScalar_act"
namespace TA
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {R R' : Type} [CommRing R] [CommRing R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
  (ψ : R →+* R') (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')

def b : pullback f t' ⟶ pullback f t :=
  pullback.lift (pullback.fst f t' ≫ 𝟙 A) (pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by
    rw [Category.assoc, Category.id_comp, pullback.condition, Category.assoc, hr])

theorem b_fst : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' ≫ 𝟙 A := pullback.lift_fst _ _ _

theorem b_fst' : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' := by rw [b_fst, Category.comp_id]

theorem b_snd : b f t t' ψ hr ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_snd _ _ _

def c : (Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛 :=
  (Scheme.Modules.pullbackComp (b f t t' ψ hr) _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (b_fst' f t t' ψ hr)).app 𝓛

theorem exists_monoidHom_transport :
    ∃ β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 t',
      (∀ θ, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ θ (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act ((c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) s :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) (θ.act s) :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ v : Rˣ, β (ThetaPt.ofScalar v) = ThetaPt.ofScalar (Units.map (ψ : R →* R') v)) ∧
      (∀ w : Γ(pullback f t, ⊤)ˣ,
        β (ThetaPt.ofUnit w) = ThetaPt.ofUnit (Units.map ((b f t t' ψ hr).appTop.hom : _ →* _) w)) := by
  apply _root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow.AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport <;> assumption

end AlgebraicGeometry.Polarisation.TA

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Surjective Scheme.Modules.pullback Spec Spec.map Scheme Flat Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules Scheme.Modules.pullbackComp"
namespace PolarisedAbelianScheme
p2m_export "AlgebraicGeometry.PolarisedAbelianScheme" "IsOfType IsPullback L A P f comm pol mk"
namespace LevelLift
p2m_open "AlgebraicGeometry.PolarisedAbelianScheme AlgebraicGeometry"

variable {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]

def HasLevelLifts {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S) {R : Type} [CommRing R] (φ : S →+* R)
    (ζ : Rˣ) : Prop :=
  ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom φ)))
    (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom φ))),
    lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
    dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
    (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
      dualLift c * lift h = ThetaPt.ofScalar (ζ ^ (c h).val) * (lift h * dualLift c))

def IsTypePoints {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S) {R : Type} [CommRing R] (φ : S →+* R)
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) u.f) : Prop :=
  (x 0 = u.L.one _ ∧ ∀ h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (h + h') = u.L.mul _ (x h) (x h')) ∧
  (∀ (k : Type) [Field k] [IsAlgClosed k] (sk : R →+* k) (h h' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))),
    Spec.map (CommRingCat.ofHom sk) ≫ (x h).1 = Spec.map (CommRingCat.ofHom sk) ≫ (x h').1 → h = h') ∧
  (∀ (R'' : Type) [CommRing R''] [Algebra R R'']
    (y : SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap R R'').comp φ))) u.f),
    Polarisation.MemKernel u.f u.L u.pol _ y ↔
      ∃ (m : ℕ) (r : Fin m → R''), Ideal.span (Set.range r) = ⊤ ∧ ∀ j, ∃ h : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))),
        Spec.map (CommRingCat.ofHom (algebraMap R'' (Localization.Away (r j)))) ≫ y.1 =
          Spec.map (CommRingCat.ofHom ((algebraMap R'' (Localization.Away (r j))).comp (algebraMap R R''))) ≫ (x h).1)

open FermatProofs.S_AlgebraicGeometry_Polarisation_exists_comp_fst_eq_and_memKernel_pullback_iff_memKernel_comp_fst.KernelMembershipPullback (memKernel_congr_base)
theorem exists_cyclotomic_typePoints (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) :
    ∃ (S₁ : Type) (_ : CommRing S₁) (_ : Algebra S S₁),
      Module.FaithfullyFlat S S₁ ∧ Algebra.Etale S S₁ ∧
      ∃ (ζ : S₁ˣ), (ζ : S₁) ^ d = 1 ∧ (∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : S₁) ^ j)) ∧
      ∃ x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap S S₁))) u.f,
        IsTypePoints δ u (algebraMap S S₁) x := by
  classical
  have : NeZero d := ⟨fun h0 => by
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => NeZero.ne (δ i)) (hδd.trans h0)⟩
  obtain ⟨-, hOT, -⟩ := hu
  obtain ⟨S', instS', algS', ffS', etS', x, hxhom, hxinj, hxker⟩ := hOT

  have hd' : IsUnit ((d : ℕ) : S') := by simpa using hd.map (algebraMap S S')
  obtain ⟨-, -, ff₁, et₁, -⟩ := AdjoinRoot.finite_free_faithfullyFlat_etale_cyclotomic_of_isUnit S' d hd'
  let S₁ : Type := AdjoinRoot (Polynomial.cyclotomic d S')
  let ζ₀ : S₁ := AdjoinRoot.root (Polynomial.cyclotomic d S')
  have hζd : ζ₀ ^ d = 1 := by
    have h1 : AdjoinRoot.mk (Polynomial.cyclotomic d S') (Polynomial.X ^ d - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (Polynomial.cyclotomic.dvd_X_pow_sub_one d S')
    rw [map_sub, map_pow, AdjoinRoot.mk_X, map_one, sub_eq_zero] at h1
    exact h1
  have hζunit : IsUnit ζ₀ := IsUnit.of_pow_eq_one hζd (NeZero.ne d)
  let ζ : S₁ˣ := hζunit.unit
  have hζ : (ζ : S₁) = ζ₀ := hζunit.unit_spec
  have : Module.FaithfullyFlat S S₁ := Module.FaithfullyFlat.trans S S' S₁
  have : Algebra.Etale S S₁ := Algebra.Etale.comp S S' S₁

  let ψ : Spec (CommRingCat.of S₁) ⟶ Spec (CommRingCat.of S') := Spec.map (CommRingCat.ofHom (algebraMap S' S₁))
  have hψ : ψ ≫ Spec.map (CommRingCat.ofHom (algebraMap S S')) = Spec.map (CommRingCat.ofHom (algebraMap S S₁)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq S S' S₁]
  refine ⟨S₁, inferInstance, inferInstance, inferInstance, inferInstance, ζ, ?_, ?_,
    fun h => GoodReductionJacobian.schemeHomOverComp ψ hψ (x h), ?_, ?_, ?_⟩
  · rw [hζ]; exact hζd
  · intro j hj hjd
    rw [hζ]
    exact AdjoinRoot.isUnit_one_sub_root_pow_of_isUnit_of_not_dvd S' d hd' j
      (fun hdj => absurd (Nat.le_of_dvd hj hdj) (not_le.mpr hjd))
  ·
    refine ⟨?_, fun h h' => ?_⟩
    · show GoodReductionJacobian.schemeHomOverComp ψ hψ (x 0) = _
      rw [hxhom.1]; exact u.L.one_natural _ _ ψ hψ
    · show GoodReductionJacobian.schemeHomOverComp ψ hψ (x (h + h')) =
        u.L.mul _ (GoodReductionJacobian.schemeHomOverComp ψ hψ (x h)) (GoodReductionJacobian.schemeHomOverComp ψ hψ (x h'))
      rw [hxhom.2]; exact u.L.mul_natural _ _ ψ hψ _ _
  ·
    intro k _ _ sk h h' heq
    apply hxinj k (sk.comp (algebraMap S' S₁)) h h'
    simp only [GoodReductionJacobian.schemeHomOverComp_coe] at heq
    simpa only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] using heq
  ·
    intro R'' _ _ y
    let algR : Algebra S' R'' := ((algebraMap S₁ R'').comp (algebraMap S' S₁)).toAlgebra
    have halg : (algebraMap S' R'') = (algebraMap S₁ R'').comp (algebraMap S' S₁) := rfl
    have hb : Spec.map (CommRingCat.ofHom ((algebraMap S₁ R'').comp (algebraMap S S₁))) =
        Spec.map (CommRingCat.ofHom ((algebraMap S' R'').comp (algebraMap S S'))) := by
      rw [halg, IsScalarTower.algebraMap_eq S S' S₁, RingHom.comp_assoc]
    have key := hxker R'' ⟨y.1, y.2.trans hb⟩
    rw [← memKernel_congr_base u.f u.L u.pol hb y (y.2.trans hb)] at key
    rw [key]
    simp only [ψ, GoodReductionJacobian.schemeHomOverComp_coe, halg, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]

section EtaleLevelLiftPieces

omit δ

theorem span_range_prod_eq_top {R : Type} [CommRing R] {K : Type} [Fintype K] [DecidableEq K] {m : K → ℕ}
    (r : (k : K) → Fin (m k) → R) (hr : ∀ k, Ideal.span (Set.range (r k)) = ⊤) :
    Ideal.span (Set.range fun f : (k : K) → Fin (m k) => ∏ k, r k (f k)) = ⊤ := by
  classical
  have hc : ∀ k, ∃ c : Fin (m k) → R, ∑ j, c j * r k j = 1 := fun k =>
    Ideal.mem_span_range_iff_exists_fun.mp ((hr k).symm ▸ Submodule.mem_top)
  choose c hc using hc
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun]
  refine ⟨fun f => ∏ k, c k (f k), ?_⟩
  calc ∑ f : (k : K) → Fin (m k), (∏ k, c k (f k)) * ∏ k, r k (f k)
      = ∑ f : (k : K) → Fin (m k), ∏ k, (c k (f k) * r k (f k)) := by
        refine Finset.sum_congr rfl fun f _ => ?_; rw [Finset.prod_mul_distrib]
    _ = ∏ k, ∑ j, c k j * r k j := (Finset.prod_univ_sum (fun _ => Finset.univ) fun k j => c k j * r k j).symm
    _ = 1 := Finset.prod_eq_one fun k _ => hc k

theorem memKernel_congr {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {R : Type} [CommRing R] {t t' : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)} (h : t = t')
    (y : SchemeHomOver t f) :
    Polarisation.MemKernel f L 𝓛 t y ↔ Polarisation.MemKernel f L 𝓛 t' ⟨y.1, by rw [← h]; exact y.2⟩ := by
  subst h; rfl

end EtaleLevelLiftPieces

omit [∀ i, NeZero (δ i)] in

theorem isTypePoints_of_comp
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {S₁ : Type} [CommRing S₁] (φ₁ : S →+* S₁) (R : Type) [CommRing R] [Algebra S₁ R]
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ₁)) u.f) (hx : IsTypePoints δ u φ₁ x)
    (x' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap S₁ R).comp φ₁))) u.f)
    (hx' : ∀ k, (x' k).1 = Spec.map (CommRingCat.ofHom (algebraMap S₁ R)) ≫ (x k).1) :
    IsTypePoints δ u ((algebraMap S₁ R).comp φ₁) x' := by
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap S₁ R)) ≫ Spec.map (CommRingCat.ofHom φ₁) =
      Spec.map (CommRingCat.ofHom ((algebraMap S₁ R).comp φ₁)) := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hcomp : ∀ k, x' k = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap S₁ R))) hψ (x k) :=
    fun k => Subtype.ext (hx' k)
  obtain ⟨⟨h0, hmul⟩, hinj, hker⟩ := hx
  refine ⟨⟨?_, fun h h' => ?_⟩, fun k' _ _ sk h h' hh => ?_, fun R'' _ _ y => ?_⟩
  · rw [hcomp, h0, RelativeGroupLaw.one_natural]
  · rw [hcomp, hcomp, hcomp, hmul, u.L.mul_natural]
  · apply hinj k' (sk.comp (algebraMap S₁ R)) h h'
    rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, Category.assoc, ← hx' h, ← hx' h', hh]
  · let : Algebra S₁ R'' := ((algebraMap R R'').comp (algebraMap S₁ R)).toAlgebra
    have ht : Spec.map (CommRingCat.ofHom ((algebraMap R R'').comp ((algebraMap S₁ R).comp φ₁))) =
        Spec.map (CommRingCat.ofHom ((algebraMap S₁ R'').comp φ₁)) := by
      rw [← RingHom.comp_assoc]
    refine (memKernel_congr u.f u.L u.pol ht y).trans ((hker R'' ⟨y.1, y.2.trans ht⟩).trans ?_)
    refine exists_congr fun m => exists_congr fun r => and_congr_right fun _ => forall_congr' fun j =>
      exists_congr fun h => ?_
    rw [hx' h, ← Category.assoc (Spec.map _), ← Spec.map_comp, ← CommRingCat.ofHom_comp, RingHom.comp_assoc]

theorem exists_cover_theta0
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {S₁ : Type} [CommRing S₁] (φ₁ : S →+* S₁)
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ₁)) u.f) (hx : IsTypePoints δ u φ₁ x) :
    ∃ (m : ℕ) (r : Fin m → S₁), Ideal.span (Set.range r) = ⊤ ∧
      ∀ j : Fin m,
        ∃ (xj : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver
            (Spec.map (CommRingCat.ofHom ((algebraMap S₁ (Localization.Away (r j))).comp φ₁))) u.f)
          (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol
            (Spec.map (CommRingCat.ofHom ((algebraMap S₁ (Localization.Away (r j))).comp φ₁)))),
          IsTypePoints δ u ((algebraMap S₁ (Localization.Away (r j))).comp φ₁) xj ∧
          (∀ k, (xj k).1 = Spec.map (CommRingCat.ofHom (algebraMap S₁ (Localization.Away (r j)))) ≫ (x k).1) ∧
          (∀ k, (θ₀ k).pt = xj k) := by
  classical

  have hid : (algebraMap S₁ S₁).comp φ₁ = φ₁ := RingHom.ext fun _ => rfl
  let y : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom ((algebraMap S₁ S₁).comp φ₁))) u.f :=
    fun k => ⟨(x k).1, by rw [hid]; exact (x k).2⟩
  have hmem : ∀ k, Polarisation.MemKernel u.f u.L u.pol _ (y k) := by
    intro k
    refine (hx.2.2 S₁ (y k)).mpr ⟨1, fun _ => 1, ?_, fun j => ⟨k, ?_⟩⟩
    · rw [Ideal.eq_top_iff_one]; exact Ideal.subset_span ⟨0, rfl⟩
    · exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ) ≫ (x k).1)
        (RingHom.ext fun _ => rfl : algebraMap S₁ (Localization.Away (1 : S₁)) = (algebraMap S₁ _).comp (algebraMap S₁ S₁))

  have HL0 := fun k => AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_thetaPt_pt_eq_of_memKernel u _ (y k) (hmem k)
  choose mK rK hrK hθK using HL0
  choose θK hθK using hθK

  let eJ := Fintype.equivFin ((k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) → Fin (mK k))
  refine ⟨Fintype.card ((k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))) → Fin (mK k)), fun i => ∏ k, rK k (eJ.symm i k), ?_, fun i => ?_⟩
  · have key := span_range_prod_eq_top rK hrK
    rw [← key]
    congr 1
    ext s
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨eJ.symm i, rfl⟩
    · rintro ⟨f, rfl⟩; exact ⟨eJ f, by rw [Equiv.symm_apply_apply]⟩

  have hunit : ∀ k, IsUnit (algebraMap S₁ (Localization.Away (∏ k, rK k (eJ.symm i k))) (rK k (eJ.symm i k))) :=
    fun k => isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem (fun k' => rK k' (eJ.symm i k')) (Finset.mem_univ k)))
      (IsLocalization.Away.algebraMap_isUnit _)
  let ψ : ∀ k, Localization.Away (rK k (eJ.symm i k)) →+* Localization.Away (∏ k, rK k (eJ.symm i k)) :=
    fun k => IsLocalization.Away.lift (rK k (eJ.symm i k)) (hunit k)
  have hψ : ∀ k (s : S₁), ψ k (algebraMap S₁ _ s) = algebraMap S₁ _ s := fun k s =>
    IsLocalization.Away.lift_eq _ (hunit k) s
  have hr : ∀ k, Spec.map (CommRingCat.ofHom (ψ k)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap S₁ (Localization.Away (rK k (eJ.symm i k))))) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap S₁ S₁).comp φ₁))) =
      Spec.map (CommRingCat.ofHom ((algebraMap S₁ (Localization.Away (∏ k, rK k (eJ.symm i k)))).comp φ₁)) := by
    intro k
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply RingHom.ext; intro s
    show ψ k (algebraMap S₁ _ (φ₁ s)) = algebraMap S₁ _ (φ₁ s)
    exact hψ k _
  have Hβ := fun k => AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport u.f u.L u.pol _ _ (ψ k) (hr k)
  choose β hβpt hβ2 hβ3 hβ4 using Hβ
  have hpt : ∀ k, ((β k (θK k (eJ.symm i k))).pt).1 =
      Spec.map (CommRingCat.ofHom (algebraMap S₁ (Localization.Away (∏ k, rK k (eJ.symm i k))))) ≫ (x k).1 := by
    intro k
    rw [hβpt, hθK, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    show Spec.map (CommRingCat.ofHom ((ψ k).comp (algebraMap S₁ _))) ≫ (x k).1 = _
    congr 3
    exact RingHom.ext (hψ k)
  exact ⟨fun k => (β k (θK k (eJ.symm i k))).pt, fun k => β k (θK k (eJ.symm i k)),
    isTypePoints_of_comp δ u φ₁ _ x hx _ hpt, hpt, fun k => rfl⟩

theorem exists_pairing_idempotents [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u)
    {R : Type} [CommRing R] (φ : S →+* R)
    (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) u.f) (hx : IsTypePoints δ u φ x)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom φ))) (hθ₀ : ∀ k, (θ₀ k).pt = x k) :
    ∃ (e : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → Rˣ)
      (ε : ((((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) → R),
      (∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))))
          (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom φ)))).obj u.pol, ⊤)),
        (θ₀ k).act ((θ₀ k').act s) =
          baseScalar u.f (Spec.map (CommRingCat.ofHom φ)) (e k k' : R) • (θ₀ k').act ((θ₀ k).act s)) ∧
      CompleteOrthogonalIdempotents ε ∧
      (∀ (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d) (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i)))),
        ε B * (e k k' : R) = ε B * (ζ : R) ^ (B k k').val) ∧
      (∀ B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d, ε B ≠ 0 →
        (∀ k₁ k₂ k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), B (k₁ + k₂) k' = B k₁ k' + B k₂ k') ∧
        (∀ k k₁ k₂ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), B k (k₁ + k₂) = B k k₁ + B k k₂) ∧
        (∀ k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), B k k = 0) ∧
        (∀ k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), (∀ k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), B k k' = 0) → k = 0)) := by
  classical
  obtain ⟨⟨hx0, hxmul⟩, hxinj, hxK⟩ := hx

  obtain ⟨e, he, he₁, he₂, hee, -, -, -⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_commutatorPairing_of_thetaPt u (Spec.map (CommRingCat.ofHom φ))
      x hx0 hxmul θ₀ hθ₀

  have he0 : ∀ k', e 0 k' = 1 := fun k' => by
    have h := he₁ 0 0 k'
    rw [add_zero] at h
    exact mul_left_cancel (a := e 0 k') (by rw [mul_one]; exact h.symm)
  have hens : ∀ (m : ℕ) (k k'), e (m • k) k' = e k k' ^ m := by
    intro m k k'
    induction m with
    | zero => rw [zero_smul, pow_zero, he0]
    | succ m ih => rw [add_smul, one_smul, he₁, ih, pow_succ]
  have hdK : ∀ k : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), d • k = 0 := by
    intro k
    have hcomp : ∀ (h : (i : Fin g) → ZMod (δ i)), d • h = 0 := fun h => by
      funext i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
      have : ((d : ℕ) : ZMod (δ i)) = 0 := by
        rw [← hδd]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem δ (Finset.mem_univ i))
      rw [this, zero_mul]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_zero, Prod.snd_zero, hcomp]
  have hed : ∀ k k', e k k' ^ d = 1 := fun k k' => by rw [← hens, hdK, he0]

  have hdR : IsUnit ((d : ℕ) : R) := by simpa using hd.map φ
  obtain ⟨ε, hε, hεe, hB⟩ :=
    CompleteOrthogonalIdempotents.exists_forall_mul_eq_mul_pow_val_of_pow_eq_one_of_isUnit_one_sub_pow
      hdR (ζ : R) hζ hζu e hed he₁ he₂ hee

  let : Algebra S R := φ.toAlgebra
  have hnd := AlgebraicGeometry.PolarisedAbelianScheme.forall_eq_zero_of_commutatorPairing_of_rootedSymmetricOfType δ hδd hd u hu
    (ζ : R) hζ hζu x hx0 hxmul hxinj hxK θ₀ hθ₀ e he ε hε hεe
  exact ⟨e, ε, he, hε, hεe, fun B hB0 => ⟨(hB B hB0).1, (hB B hB0).2.1, (hB B hB0).2.2, hnd B hB0⟩⟩

open FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_commutatorPairing_eq_pow (AlgebraicGeometry.Polarisation.TA.specMap_algebraMap)
theorem exists_faithfullyFlat_etale_hasLevelLifts_piece [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {R : Type} [CommRing R] (φ : S →+* R) (hdR : IsUnit ((d : ℕ) : R))
    (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) u.f)
    (hx0 : x 0 = u.L.one _) (hx : ∀ k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), x (k + k') = u.L.mul _ (x k) (x k'))
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom φ))) (hθ₀ : ∀ k, (θ₀ k).pt = x k)
    (e : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → Rˣ)
    (he : ∀ (k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))))
        (s : Γ((Scheme.Modules.pullback (pullback.fst u.f (Spec.map (CommRingCat.ofHom φ)))).obj u.pol, ⊤)),
      (θ₀ k).act ((θ₀ k').act s) =
        baseScalar u.f (Spec.map (CommRingCat.ofHom φ)) (e k k' : R) • (θ₀ k').act ((θ₀ k).act s))
    (ε₀ : R) (hε₀ : IsIdempotentElem ε₀)
    (B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d)
    (hεe : ∀ k k' : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))), ε₀ * (e k k' : R) = ε₀ * (ζ : R) ^ (B k k').val)
    (hadd₁ : ∀ a b c, B (a + b) c = B a c + B b c) (hadd₂ : ∀ a b c, B a (b + c) = B a b + B a c)
    (halt : ∀ a, B a a = 0) (hnd : ∀ a, (∀ b, B a b = 0) → a = 0) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra (Localization.Away ε₀) R'),
      Module.FaithfullyFlat (Localization.Away ε₀) R' ∧ Algebra.Etale (Localization.Away ε₀) R' ∧
      HasLevelLifts δ u
        ((algebraMap (Localization.Away ε₀) R').comp ((algebraMap R (Localization.Away ε₀)).comp φ))
        (Units.map ((algebraMap (Localization.Away ε₀) R').comp (algebraMap R (Localization.Away ε₀)) : R →* R') ζ) := by
  classical
  let algSR : Algebra S R := φ.toAlgebra
  have hφ : algebraMap S R = φ := rfl

  have hψε₀ : algebraMap R (Localization.Away ε₀) ε₀ = 1 := by
    have hu : IsUnit (algebraMap R (Localization.Away ε₀) ε₀) := IsLocalization.Away.algebraMap_isUnit ε₀
    have hid : algebraMap R (Localization.Away ε₀) ε₀ * algebraMap R (Localization.Away ε₀) ε₀ =
        algebraMap R (Localization.Away ε₀) ε₀ := by rw [← map_mul, hε₀.eq]

    exact hu.mul_left_cancel (hid.trans (mul_one _).symm)

  have hψe : ∀ k k', Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) (e k k') =
      Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ ^ (B k k').val := by
    intro k k'
    ext
    have := congrArg (algebraMap R (Localization.Away ε₀)) (hεe k k')
    rw [map_mul, map_mul, hψε₀, one_mul, one_mul, map_pow] at this
    simpa [Units.val_pow_eq_pow_val] using this

  have hr : Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀))) ≫ Spec.map (CommRingCat.ofHom φ) =
      Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away ε₀))) := by
    rw [← hφ]; exact AlgebraicGeometry.Polarisation.TA.specMap_algebraMap (S := S) R (Localization.Away ε₀)
  obtain ⟨β, hβpt, -, hβsc, -⟩ := AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport u.f u.L u.pol
    (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away ε₀))))
    (algebraMap R (Localization.Away ε₀)) hr

  have hHeisR : ∀ k k', θ₀ k * θ₀ k' = ThetaPt.ofScalar (e k k') * (θ₀ k' * θ₀ k) := by
    intro k k'
    apply AlgebraicGeometry.PolarisedAbelianScheme.thetaPt_eq_of_pt_eq_of_forall_act_eq u
    · rw [ThetaPt.mul_pt, ThetaPt.mul_pt, ThetaPt.mul_pt, ThetaPt.ofScalar_pt, u.L.one_mul]; exact u.comm _ _ _
    · intro s; rw [ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.ofScalar_act, he]
  have hBε : ∀ (k k') (s : Γ((Scheme.Modules.pullback (pullback.fst u.f
      (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away ε₀)))))).obj u.pol, ⊤)),
      (β (θ₀ k)).act ((β (θ₀ k')).act s) =
        baseScalar u.f (Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away ε₀))))
          ((Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ : Localization.Away ε₀) ^ (B k k').val) •
          (β (θ₀ k')).act ((β (θ₀ k)).act s) := by
    intro k k' s
    have h1 : β (θ₀ k) * β (θ₀ k') =
        ThetaPt.ofScalar (Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ ^ (B k k').val) *
          (β (θ₀ k') * β (θ₀ k)) := by
      rw [← map_mul, hHeisR, map_mul, map_mul, hβsc, hψe]
    rw [← ThetaPt.mul_act, h1, ThetaPt.mul_act, ThetaPt.mul_act, ThetaPt.ofScalar_act, Units.val_pow_eq_pow_val]

  have hx0' : schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x 0) = u.L.one _ := by
    rw [hx0]; exact u.L.one_natural _ _ _ hr
  have hx' : ∀ k k', schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x (k + k')) =
      u.L.mul _ (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x k))
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x k')) := fun k k' => by
    rw [← u.L.mul_natural _ _ _ hr, ← hx]
  have hθ' : ∀ k, (β (θ₀ k)).pt = schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x k) :=
    fun k => Subtype.ext (by rw [hβpt, GoodReductionJacobian.schemeHomOverComp_coe, hθ₀])

  have hdε : IsUnit ((d : ℕ) : Localization.Away ε₀) := by
    have := hdR.map (algebraMap R (Localization.Away ε₀)); rwa [map_natCast] at this
  have hζε₀ : ((Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ : Localization.Away ε₀)) ^ d = 1 := by
    show (algebraMap R (Localization.Away ε₀) ζ) ^ d = 1
    rw [← map_pow, hζ, map_one]
  have hζuε : ∀ j : ℕ, 0 < j → j < d →
      IsUnit (1 - ((Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ : Localization.Away ε₀)) ^ j) := by
    intro j hj hj'
    show IsUnit (1 - (algebraMap R (Localization.Away ε₀) ζ) ^ j)
    have := (hζu j hj hj').map (algebraMap R (Localization.Away ε₀))
    rwa [map_sub, map_one, map_pow] at this
  obtain ⟨R', instR', algR', algSR', hst, hff, het, lift, dualLift, hl0, hlm, hd0, hdm, hH⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_of_commutatorPairing_eq_pow δ hδd u hdε
      (Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ) hζε₀ hζuε
      (fun k => schemeHomOverComp (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away ε₀)))) hr (x k)) hx0' hx'
      (fun k => β (θ₀ k)) hθ' B hBε hadd₁ hadd₂ halt hnd
  refine ⟨R', instR', algR', hff, het, ?_⟩

  have hmap : (algebraMap (Localization.Away ε₀) R').comp ((algebraMap R (Localization.Away ε₀)).comp φ) = algebraMap S R' := by
    rw [IsScalarTower.algebraMap_eq S (Localization.Away ε₀) R', IsScalarTower.algebraMap_eq S R (Localization.Away ε₀), hφ]
  have hunit : Units.map ((algebraMap (Localization.Away ε₀) R').comp (algebraMap R (Localization.Away ε₀)) : R →* R') ζ =
      Units.map (algebraMap (Localization.Away ε₀) R' : Localization.Away ε₀ →* R')
        (Units.map (algebraMap R (Localization.Away ε₀) : R →* Localization.Away ε₀) ζ) := by
    ext; rfl
  rw [hmap, hunit]
  exact ⟨lift, dualLift, hl0, hlm, hd0, hdm, hH⟩

theorem hasLevelLifts_pi
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    {m : ℕ} (Rp : Fin m → Type) [∀ p, CommRing (Rp p)] (φ : ∀ p, S →+* Rp p)
    (ζ : ∀ p, (Rp p)ˣ) (hL : ∀ p, HasLevelLifts δ u (φ p) (ζ p)) :
    HasLevelLifts δ u (RingHom.pi φ) (MulEquiv.piUnits.symm ζ) :=
  AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_pi_of_forall_exists_levelLifts δ u Rp φ ζ hL

theorem comap_pi_tower_surjective {S₁ : Type} [CommRing S₁] {m : ℕ} (r : Fin m → S₁) (hr : Ideal.span (Set.range r) = ⊤)
    (Rp : Fin m → Type) [∀ j, CommRing (Rp j)] [∀ j, Algebra (Localization.Away (r j)) (Rp j)]
    [∀ j, Module.FaithfullyFlat (Localization.Away (r j)) (Rp j)] :
    Function.Surjective (PrimeSpectrum.comap (RingHom.pi fun j =>
      (algebraMap (Localization.Away (r j)) (Rp j)).comp (algebraMap S₁ (Localization.Away (r j))))) := by
  intro q
  have hq : ∃ j, r j ∉ q.asIdeal := by
    by_contra h
    push Not at h
    have : Ideal.span (Set.range r) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
    rw [hr] at this
    exact q.isPrime.ne_top (top_le_iff.mp this)
  obtain ⟨j, hj⟩ := hq
  have hdisj : Disjoint (↑(Submonoid.powers (r j)) : Set S₁) ↑q.asIdeal := by
    rw [Ideal.disjoint_powers_iff_notMem _ q.isPrime.isRadical]
    exact hj
  have hP : (Ideal.map (algebraMap S₁ (Localization.Away (r j))) q.asIdeal).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers (r j)) _ q.asIdeal q.isPrime hdisj

  obtain ⟨Q, hQ⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := Localization.Away (r j)) (B := Rp j)
    ⟨_, hP⟩
  refine ⟨⟨Ideal.comap (Pi.evalRingHom Rp j) Q.asIdeal, Ideal.IsPrime.comap _⟩, ?_⟩
  ext x
  change x ∈ Ideal.comap _ (Ideal.comap (Pi.evalRingHom Rp j) Q.asIdeal) ↔ x ∈ q.asIdeal
  rw [Ideal.comap_comap]
  have hcomp : (Pi.evalRingHom Rp j).comp (RingHom.pi fun j =>
      (algebraMap (Localization.Away (r j)) (Rp j)).comp (algebraMap S₁ (Localization.Away (r j)))) =
      (algebraMap (Localization.Away (r j)) (Rp j)).comp (algebraMap S₁ (Localization.Away (r j))) := by
    ext y; rfl
  rw [hcomp, ← Ideal.comap_comap]
  have hQ' : Ideal.comap (algebraMap (Localization.Away (r j)) (Rp j)) Q.asIdeal =
      Ideal.map (algebraMap S₁ (Localization.Away (r j))) q.asIdeal := by
    have := congrArg PrimeSpectrum.asIdeal hQ
    exact this
  rw [hQ']
  have hunder := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers (r j)) (Localization.Away (r j))
    q.isPrime hdisj
  rw [Ideal.under_def] at hunder
  rw [hunder]

theorem faithfullyFlat_and_etale_pi_tower
    {S : Type} [CommRing S] (S₁ : Type) [CommRing S₁] [Algebra S S₁] [Module.FaithfullyFlat S S₁] [Algebra.Etale S S₁]
    {m : ℕ} (r : Fin m → S₁) (hr : Ideal.span (Set.range r) = ⊤)
    (Rp : Fin m → Type) [∀ j, CommRing (Rp j)] [∀ j, Algebra (Localization.Away (r j)) (Rp j)]
    [∀ j, Module.FaithfullyFlat (Localization.Away (r j)) (Rp j)] [∀ j, Algebra.Etale (Localization.Away (r j)) (Rp j)] :
    letI : Algebra S (Π j, Rp j) :=
      (RingHom.pi fun j => (algebraMap (Localization.Away (r j)) (Rp j)).comp
        ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁))).toAlgebra
    Module.FaithfullyFlat S (Π j, Rp j) ∧ Algebra.Etale S (Π j, Rp j) := by

  let algj : ∀ j, Algebra S (Rp j) := fun j =>
    ((algebraMap (Localization.Away (r j)) (Rp j)).comp ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁))).toAlgebra
  have : ∀ j, IsScalarTower S (Localization.Away (r j)) (Rp j) := fun j =>
    IsScalarTower.of_algebraMap_eq (fun x => rfl)
  have : ∀ j, Algebra.Etale S (Rp j) := fun j => Algebra.Etale.comp S (Localization.Away (r j)) (Rp j)
  have : ∀ j, Module.Flat S (Rp j) := fun j => Module.Flat.trans S (Localization.Away (r j)) (Rp j)
  have hE : Algebra.Etale S (Π j, Rp j) := inferInstance
  have hF : Module.Flat S (Π j, Rp j) := inferInstance
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap S (Π j, Rp j))) := by
    have h1 := comap_pi_tower_surjective r hr Rp
    have h2 := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := S₁)
    have : algebraMap S (Π j, Rp j) = (RingHom.pi fun j =>
        (algebraMap (Localization.Away (r j)) (Rp j)).comp (algebraMap S₁ (Localization.Away (r j)))).comp
        (algebraMap S S₁) := by
      ext x j; rfl
    rw [this, PrimeSpectrum.comap_comp]
    exact h2.comp h1
  have hFF : Module.FaithfullyFlat S (Π j, Rp j) := Module.FaithfullyFlat.of_comap_surjective hsurj
  exact ⟨hFF, hE⟩

theorem strong_piUnits {P : Type} [Fintype P] (Rp : P → Type) [∀ p, CommRing (Rp p)] (d : ℕ) (ζ : ∀ p, (Rp p)ˣ)
    (hζ : ∀ p, (ζ p : Rp p) ^ d = 1) (hζu : ∀ p (j : ℕ), 0 < j → j < d → IsUnit (1 - (ζ p : Rp p) ^ j)) :
    ((MulEquiv.piUnits.symm ζ : (Π p, Rp p)ˣ) : Π p, Rp p) ^ d = 1 ∧
      ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - ((MulEquiv.piUnits.symm ζ : (Π p, Rp p)ˣ) : Π p, Rp p) ^ j) := by
  refine ⟨funext fun p => ?_, fun j hj hj' => ?_⟩
  · simpa using hζ p
  · rw [Pi.isUnit_iff]
    intro p
    simpa using hζu p j hj hj'

theorem exists_faithfullyFlat_etale_hasLevelLifts [NeZero d] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u)
    {R : Type} [CommRing R] (φ : S →+* R)
    (ζ : Rˣ) (hζ : (ζ : R) ^ d = 1) (hζu : ∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : R) ^ j))
    (x : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → SchemeHomOver (Spec.map (CommRingCat.ofHom φ)) u.f) (hx : IsTypePoints δ u φ x)
    (θ₀ : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom φ))) (hθ₀ : ∀ k, (θ₀ k).pt = x k) :
    ∃ (R' : Type) (_ : CommRing R') (_ : Algebra R R'),
      Module.FaithfullyFlat R R' ∧ Algebra.Etale R R' ∧
      HasLevelLifts δ u ((algebraMap R R').comp φ) (Units.map (algebraMap R R' : R →* R') ζ) := by

  classical

  obtain ⟨e, ε, he, hε, hεe, hnd⟩ := exists_pairing_idempotents δ hδd hd u hu φ ζ hζ hζu x hx θ₀ hθ₀

  let eP := Fintype.equivFin {B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d // ε B ≠ 0}
  let r : Fin (Fintype.card {B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d // ε B ≠ 0}) → R := fun j => ε (eP.symm j).1
  have hr : Ideal.span (Set.range r) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hε.complete]
    refine Ideal.sum_mem _ fun B _ => ?_
    by_cases hB : ε B = 0
    · rw [hB]; exact Ideal.zero_mem _
    · exact Ideal.subset_span ⟨eP ⟨B, hB⟩, by simp only [r, Equiv.symm_apply_apply]⟩
  have hdR : IsUnit ((d : ℕ) : R) := by simpa using hd.map φ

  have HB := fun j => exists_faithfullyFlat_etale_hasLevelLifts_piece δ hδd u φ hdR ζ hζ hζu x hx.1.1 hx.1.2 θ₀ hθ₀ e he (r j)
    (hε.idem _) (eP.symm j).1 (hεe _) (hnd _ (eP.symm j).2).1 (hnd _ (eP.symm j).2).2.1 (hnd _ (eP.symm j).2).2.2.1
    (hnd _ (eP.symm j).2).2.2.2
  choose Rp instR instA hff het hLL using HB
  let : ∀ j, CommRing (Rp j) := instR
  let : ∀ j, Algebra (Localization.Away (r j)) (Rp j) := instA
  have : ∀ j, Module.FaithfullyFlat (Localization.Away (r j)) (Rp j) := hff
  have : ∀ j, Algebra.Etale (Localization.Away (r j)) (Rp j) := het

  have hLL' := hasLevelLifts_pi δ u Rp
    (fun j => (algebraMap (Localization.Away (r j)) (Rp j)).comp ((algebraMap R (Localization.Away (r j))).comp φ))
    (fun j => Units.map ((algebraMap (Localization.Away (r j)) (Rp j)).comp (algebraMap R (Localization.Away (r j))) : R →* Rp j) ζ)
    hLL

  obtain ⟨hffPi, hetPi⟩ := faithfullyFlat_and_etale_pi_tower (S := R) R r hr Rp
  refine ⟨((j : Fin (Fintype.card {B : (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → (((i : Fin g) → ZMod (δ i)) × ((i : Fin g) → ZMod (δ i))) → ZMod d // ε B ≠ 0})) → Rp j), inferInstance,
    (RingHom.pi fun j => (algebraMap (Localization.Away (r j)) (Rp j)).comp
        ((algebraMap R (Localization.Away (r j))).comp (algebraMap R R))).toAlgebra, hffPi, hetPi, ?_⟩
  convert hLL' using 2 <;> first | rfl

end AlgebraicGeometry.PolarisedAbelianScheme.LevelLift

open AlgebraicGeometry.PolarisedAbelianScheme.LevelLift

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_of_rootedSymmetricOfType
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'),
      Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      ∃ (ζ : S'ˣ), (ζ : S') ^ d = 1 ∧ (∀ j : ℕ, 0 < j → j < d → IsUnit (1 - (ζ : S') ^ j)) ∧
      ∃ (lift : ((i : Fin g) → ZMod (δ i)) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
        (dualLift : (((i : Fin g) → ZMod (δ i)) →+ ZMod d) → ThetaPt u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S S')))),
        lift 0 = 1 ∧ (∀ h h' : ((i : Fin g) → ZMod (δ i)), lift (h + h') = lift h * lift h') ∧
        dualLift 0 = 1 ∧ (∀ c c' : ((i : Fin g) → ZMod (δ i)) →+ ZMod d, dualLift (c + c') = dualLift c * dualLift c') ∧
        (∀ (c : ((i : Fin g) → ZMod (δ i)) →+ ZMod d) (h : ((i : Fin g) → ZMod (δ i))),
          dualLift c * lift h = ThetaPt.ofScalar (ζ ^ (c h).val) * (lift h * dualLift c)) := by
  classical
  have : NeZero d := ⟨fun h0 => by
    have h1 : ∀ i, δ i ≠ 0 := fun i => (NeZero.ne (δ i))
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => h1 i) (hδd.trans h0)⟩

  obtain ⟨S₁, _, _, hff₁, het₁, ζ, hζ, hζu, x, hx⟩ := exists_cyclotomic_typePoints δ hδd hd u hu

  obtain ⟨m, r, hr, exists_opens_agree_mem⟩ := exists_cover_theta0 δ u (algebraMap S S₁) x hx
  choose xj θ₀ hxj hxjx hθ₀ using exists_opens_agree_mem

  have hdj : ∀ j, IsUnit ((d : ℕ) : Localization.Away (r j)) := fun j => by
    have := (hd.map (algebraMap S S₁)).map (algebraMap S₁ (Localization.Away (r j)))
    rwa [map_natCast, map_natCast] at this
  have hζj : ∀ j, (((Units.map (algebraMap S₁ (Localization.Away (r j)) : S₁ →* Localization.Away (r j)) ζ : (Localization.Away (r j))ˣ) : Localization.Away (r j))) ^ d = 1 :=
    fun j => by rw [Units.coe_map, MonoidHom.coe_coe, ← map_pow, hζ, map_one]
  have hζuj : ∀ j (i : ℕ), 0 < i → i < d →
      IsUnit (1 - (((Units.map (algebraMap S₁ (Localization.Away (r j)) : S₁ →* Localization.Away (r j)) ζ : (Localization.Away (r j))ˣ) : Localization.Away (r j))) ^ i) :=
    fun j i hi hi' => by
      have := (hζu i hi hi').map (algebraMap S₁ (Localization.Away (r j)))
      rwa [map_sub, map_one, map_pow] at this
  have hB3 := fun j => exists_faithfullyFlat_etale_hasLevelLifts δ hδd hd u hu
    ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁))
    (Units.map (algebraMap S₁ (Localization.Away (r j)) : S₁ →* Localization.Away (r j)) ζ) (hζj j) (hζuj j) (xj j) (hxj j) (θ₀ j) (hθ₀ j)
  choose Rp instR instA hffp hetp hLLp using hB3

  let : ∀ j, CommRing (Rp j) := instR
  let : ∀ j, Algebra (Localization.Away (r j)) (Rp j) := instA
  have : ∀ j, Module.FaithfullyFlat (Localization.Away (r j)) (Rp j) := hffp
  have : ∀ j, Algebra.Etale (Localization.Away (r j)) (Rp j) := hetp
  have := hff₁
  have := het₁
  let φ : ∀ j, S →+* Rp j := fun j => (algebraMap (Localization.Away (r j)) (Rp j)).comp
    ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁))
  let ζp : ∀ j, (Rp j)ˣ := fun j =>
    Units.map (algebraMap (Localization.Away (r j)) (Rp j) : _ →* _) (Units.map (algebraMap S₁ (Localization.Away (r j)) : S₁ →* Localization.Away (r j)) ζ)
  have hLL : HasLevelLifts δ u (RingHom.pi φ) (MulEquiv.piUnits.symm ζp) :=
    hasLevelLifts_pi δ u Rp φ ζp (fun j => hLLp j)
  obtain ⟨hffPi, hetPi⟩ := faithfullyFlat_and_etale_pi_tower (S := S) S₁ r hr Rp
  have hζp : ∀ j, (ζp j : Rp j) ^ d = 1 := fun j => by
    change ((algebraMap (Localization.Away (r j)) (Rp j))
      (((Units.map (algebraMap S₁ (Localization.Away (r j)) : S₁ →* Localization.Away (r j)) ζ : (Localization.Away (r j))ˣ) : Localization.Away (r j)))) ^ d = 1
    rw [← map_pow, hζj, map_one]
  have hζpu : ∀ j (i : ℕ), 0 < i → i < d → IsUnit (1 - (ζp j : Rp j) ^ i) := fun j i hi hi' => by
    have := (hζuj j i hi hi').map (algebraMap (Localization.Away (r j)) (Rp j))
    rw [map_sub, map_one, map_pow] at this
    exact this
  obtain ⟨hzPi, hzPiu⟩ := strong_piUnits Rp d ζp hζp hζpu
  let algPi : Algebra S (Π j, Rp j) := (RingHom.pi φ).toAlgebra
  refine ⟨((j : Fin m) → Rp j), inferInstance, algPi, hffPi, hetPi, MulEquiv.piUnits.symm ζp, hzPi, hzPiu, ?_⟩

  exact hLL
end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_rootedSymmetricOfType
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover


p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry.Polarisation TopologicalSpace Opposite"

open scoped BigOperators

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Scheme.Hom.preimage_inf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Modules.restrictFunctor Scheme.Modules.Hom.id_app Scheme.Modules.restrictAdjunction IsOpenImmersion Scheme.Hom.comp_appTop Flat Scheme.Hom.opensRange_of_isIso Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules.pullbackPushforwardAdjunction Scheme.Hom.opensRange_comp_of_isIso Scheme.Modules Scheme.Hom.opensRange_pullbackFst Scheme.Modules.pullbackComp Scheme.ΓSpecIso Polarisation.ThetaPt PolarisedAbelianScheme Scheme.Modules.pullbackLocalSection Scheme.Modules.pullbackLocalSection_def Scheme.Modules.pullbackLocalSection_sum Scheme.Modules.pullbackLocalSection_smul Polarisation.ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one"
namespace Polarisation
p2m_export "AlgebraicGeometry.Polarisation" "ThetaPt.ofUnit ThetaPt.ofScalar baseScalar SchrodingerFrame ThetaPt.exists_monoidHom_pt_comp_eq_act_eq_of_isPullback"
namespace ThetaPtGlue
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

section Cover

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
  {m : ℕ} (ε : Fin m → R)
  (b : ∀ j, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t)
  (hb₁ : ∀ j, b j ≫ pullback.fst f t =
    pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))
  (hb₂ : ∀ j, b j ≫ pullback.snd f t =
    pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))

theorem opensRange_specMap_away (r : R) :
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))).opensRange =
      PrimeSpectrum.basicOpen r :=
  Opens.ext (PrimeSpectrum.localization_away_comap_range (Localization.Away r) r)

end Cover

theorem pullbackLocalSection_eq_restrict {X Y : Scheme.{0}} (g : Y ⟶ X) [IsOpenImmersion g] (M : X.Modules)
    (w : Γ(M, ⊤)) :
    Scheme.Modules.pullbackLocalSection (U := ⊤) g w =
      (((Scheme.Modules.pushforward g).map
          (((Scheme.Modules.restrictAdjunction g).leftAdjointUniq
            (Scheme.Modules.pullbackPushforwardAdjunction g)).hom.app M)).app ⊤)
        ((((Scheme.Modules.restrictAdjunction g).unit.app M).app ⊤) w) := by
  rw [Scheme.Modules.pullbackLocalSection_def, ← Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.restrictAdjunction g) (Scheme.Modules.pullbackPushforwardAdjunction g) M]
  rfl

end AlgebraicGeometry.Polarisation.ThetaPtGlue

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Scheme.Hom.preimage_inf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Modules.restrictFunctor Scheme.Modules.Hom.id_app Scheme.Modules.restrictAdjunction IsOpenImmersion Scheme.Hom.comp_appTop Flat Scheme.Hom.opensRange_of_isIso Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules.pullbackPushforwardAdjunction Scheme.Hom.opensRange_comp_of_isIso Scheme.Modules Scheme.Hom.opensRange_pullbackFst Scheme.Modules.pullbackComp Scheme.ΓSpecIso"
namespace Polarisation
namespace EtaleSchrodingerFrameOfCover
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

open AlgebraicGeometry.Polarisation.ThetaPtGlue

section Generic

variable {X : Scheme.{0}} (M : X.Modules)

def chartMap {Y : Scheme.{0}} (b : Y ⟶ X) {N : Y.Modules} (c : (Scheme.Modules.pullback b).obj M ≅ N) (s : Γ(M, ⊤)) :
    Γ(N, ⊤) :=
  c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection (U := ⊤) b s : Γ((Scheme.Modules.pullback b).obj M, ⊤))

theorem chartMap_def {Y : Scheme.{0}} (b : Y ⟶ X) {N : Y.Modules} (c : (Scheme.Modules.pullback b).obj M ≅ N)
    (s : Γ(M, ⊤)) :
    chartMap M b c s =
      c.hom.app ⊤ (Scheme.Modules.pullbackLocalSection (U := ⊤) b s : Γ((Scheme.Modules.pullback b).obj M, ⊤)) := rfl

theorem chartMap_sum {Y : Scheme.{0}} (b : Y ⟶ X) {N : Y.Modules} (c : (Scheme.Modules.pullback b).obj M ≅ N)
    {ι : Type} (T : Finset ι) (s : ι → Γ(M, ⊤)) :
    chartMap M b c (∑ i ∈ T, s i) = ∑ i ∈ T, chartMap M b c (s i) := by
  rw [chartMap_def, Scheme.Modules.pullbackLocalSection_sum]
  exact map_sum (c.hom.app ⊤).hom _ _

theorem chartMap_smul {Y : Scheme.{0}} (b : Y ⟶ X) {N : Y.Modules} (c : (Scheme.Modules.pullback b).obj M ≅ N)
    (g : Γ(X, ⊤)) (s : Γ(M, ⊤)) : chartMap M b c (g • s) = b.appTop g • chartMap M b c s := by
  rw [chartMap_def, chartMap_def]
  have h1 : Scheme.Modules.pullbackLocalSection (U := ⊤) b (g • s) =
      HSMul.hSMul (α := Γ(Y, ⊤)) (β := Γ((Scheme.Modules.pullback b).obj M, ⊤)) (b.appTop g)
        (Scheme.Modules.pullbackLocalSection (U := ⊤) b s) :=
    Scheme.Modules.pullbackLocalSection_smul b g s
  rw [h1, Scheme.Modules.Hom.app_smul]

variable {ι : Type} {Y : ι → Scheme.{0}} (b : ∀ j, Y j ⟶ X) [∀ j, IsOpenImmersion (b j)]
  {N : ∀ j, (Y j).Modules} (c : ∀ j, (Scheme.Modules.pullback (b j)).obj M ≅ N j)

open FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.AlgebraicGeometry.Polarisation.ThetaPtGlue (eq_of_forall_pullbackLocalSection_eq)
theorem eq_of_forall_chartMap_eq (hcov : ⨆ j, (b j).opensRange = ⊤) (s s' : Γ(M, ⊤))
    (h : ∀ j, chartMap M (b j) (c j) s = chartMap M (b j) (c j) s') : s = s' := by
  apply eq_of_forall_pullbackLocalSection_eq M b hcov
  intro j
  have hinj : Function.Injective ((c j).hom.app ⊤) := by
    intro a a' haa
    have := congrArg ((c j).inv.app ⊤) haa
    simpa only [← CategoryTheory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app, CategoryTheory.id_apply] using this
  exact hinj (h j)

theorem eq_of_eq_bot (V : X.Opens) (hV : V = ⊥) (a a' : Γ(M, V)) : a = a' := by
  let F : TopCat.Sheaf Ab X.carrier := (SheafOfModules.toSheaf _).obj M
  exact TopCat.Sheaf.eq_of_locally_eq' F (fun i : Empty => (⊥ : X.Opens)) V (fun i => i.elim) (hV.le.trans bot_le)
    a a' (fun i => i.elim)

open FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.AlgebraicGeometry.Scheme.Modules.Iso (hom_app_inv_app_apply')
theorem exists_forall_chartMap_eq (hcov : ⨆ j, (b j).opensRange = ⊤)
    (hdisj : ∀ j l, j ≠ l → (b j).opensRange ⊓ (b l).opensRange = ⊥) (v : ∀ j, Γ(N j, ⊤)) :
    ∃ s : Γ(M, ⊤), ∀ j, chartMap M (b j) (c j) s = v j := by

  obtain ⟨e, he⟩ : ∃ e : ∀ j, (Scheme.Modules.pushforward (b j)).obj ((Scheme.Modules.restrictFunctor (b j)).obj M) ≅
      (Scheme.Modules.pushforward (b j)).obj ((Scheme.Modules.pullback (b j)).obj M),
      ∀ j, (e j).hom = (Scheme.Modules.pushforward (b j)).map
        (((Scheme.Modules.restrictAdjunction (b j)).leftAdjointUniq
          (Scheme.Modules.pullbackPushforwardAdjunction (b j))).hom.app M) :=
    ⟨fun j => (Scheme.Modules.pushforward (b j)).mapIso
      (((Scheme.Modules.restrictAdjunction (b j)).leftAdjointUniq
        (Scheme.Modules.pullbackPushforwardAdjunction (b j))).app M), fun j => rfl⟩
  have hU : ∀ j, (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤) = (b j).opensRange := fun j => (b j).image_top_eq_opensRange
  have hcover : (⊤ : X.Opens) ≤ ⨆ j, (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤) := by
    rw [show (fun j => (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤)) = fun j => (b j).opensRange from funext hU, hcov]
  let F : TopCat.Sheaf Ab X.carrier := (SheafOfModules.toSheaf _).obj M

  have hcompat : TopCat.Presheaf.IsCompatible F.1 (fun j => (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤))
      (fun j => ((e j).inv.app ⊤ ((c j).inv.app ⊤ (v j)) : Γ(M, (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤)))) := by
    intro j l
    by_cases hjl : j = l
    · subst hjl; rfl
    · apply eq_of_eq_bot M
      change (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤) ⊓ (b l) ''ᵁ ((b l) ⁻¹ᵁ ⊤) = ⊥
      rw [hU, hU, hdisj j l hjl]
  obtain ⟨s, hs⟩ := (TopCat.Sheaf.existsUnique_gluing' F (fun j => (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤)) ⊤
    (fun j => homOfLE ((b j).image_preimage_le ⊤)) hcover
    (fun j => ((e j).inv.app ⊤ ((c j).inv.app ⊤ (v j)) : Γ(M, (b j) ''ᵁ ((b j) ⁻¹ᵁ ⊤)))) hcompat).exists
  refine ⟨s, fun j => ?_⟩
  rw [chartMap_def, pullbackLocalSection_eq_restrict, ← he]
  change (c j).hom.app ⊤ ((e j).hom.app ⊤ (F.1.map (homOfLE ((b j).image_preimage_le ⊤)).op s)) = v j
  rw [hs j]
  change (c j).hom.app ⊤ ((e j).hom.app ⊤ ((e j).inv.app ⊤ ((c j).inv.app ⊤ (v j)))) = v j
  rw [hom_app_inv_app_apply' (e j), hom_app_inv_app_apply' (c j)]

def compCongrIso {X' Y' Z' : Scheme.{0}} (p : X' ⟶ Y') (q : Y' ⟶ Z') (r : X' ⟶ Z') (h : p ≫ q = r) (M' : Z'.Modules) :
    (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M') ≅ (Scheme.Modules.pullback r).obj M' :=
  (Scheme.Modules.pullbackComp p q).app M' ≪≫ (Scheme.Modules.pullbackCongr h).app M'

end Generic

section Chart

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) {m : ℕ} (ε : Fin m → R)

def chart (j : Fin m) :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t :=
  pullback.lift (pullback.fst f _)
    (pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))))
    (by rw [Category.assoc]; exact pullback.condition)

theorem chart_fst (j : Fin m) : chart f t ε j ≫ pullback.fst f t = pullback.fst f _ := pullback.lift_fst _ _ _

theorem chart_snd (j : Fin m) :
    chart f t ε j ≫ pullback.snd f t =
      pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) :=
  pullback.lift_snd _ _ _

end Chart

theorem appTop_baseScalar {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
    {R R' : Type} [CommRing R] [CommRing R']
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
    (φ : R →+* R') (b : pullback f t' ⟶ pullback f t)
    (hb₂ : b ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom φ)) (x : R) :
    b.appTop (baseScalar f t x) = baseScalar f t' (φ x) := by
  have key : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (pullback.snd f t).appTop ≫ b.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (CommRingCat.of R')).inv ≫ (pullback.snd f t').appTop := by
    rw [← Scheme.Hom.comp_appTop, hb₂, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  have := congrArg (fun k => k.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
  exact this

theorem algebraMap_away_apply_eq_one {R : Type} [CommRing R] (e : R) (he : IsIdempotentElem e) :
    algebraMap R (Localization.Away e) e = 1 := by
  obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away e) e
  have hu2 : u * u = u := by rw [Units.ext_iff] at *; push_cast; rw [hu, ← map_mul, he.eq]
  have : u = 1 := by simpa using hu2
  rw [← hu, this, Units.val_one]

theorem algebraMap_pi_away_bijective {R : Type} [CommRing R] {m : ℕ} (ε : Fin m → R)
    (hε : ∀ j, IsIdempotentElem (ε j)) (hsum : ∑ j, ε j = 1) (horth : ∀ j l, j ≠ l → ε j * ε l = 0) :
    Function.Bijective (fun x : R => fun j => algebraMap R (Localization.Away (ε j)) x) := by
  classical
  have hmul : ∀ j (x x' : R), algebraMap R (Localization.Away (ε j)) x = algebraMap R (Localization.Away (ε j)) x' →
      ε j * x = ε j * x' := by
    intro j x x' h
    obtain ⟨⟨c, hc⟩, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (ε j)) _).mp h
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hc
    have : ε j * (ε j ^ n * x) = ε j * (ε j ^ n * x') := by rw [hcx]
    rcases n with _ | n
    · simpa using this
    · simpa only [(hε j).pow_succ_eq, ← mul_assoc, (hε j).eq] using this
  constructor
  · intro x x' h
    have hj : ∀ j, ε j * x = ε j * x' := fun j => hmul j x x' (congrFun h j)
    calc x = (∑ j, ε j) * x := by rw [hsum, one_mul]
      _ = ∑ j, ε j * x' := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => hj j
      _ = x' := by rw [← Finset.sum_mul, hsum, one_mul]
  · intro y
    choose x hx using fun j => IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (ε j) (hε j)
      (S := Localization.Away (ε j)) (y j)
    refine ⟨∑ l, ε l * x l, funext fun j => ?_⟩
    change algebraMap R (Localization.Away (ε j)) (∑ l, ε l * x l) = y j
    rw [map_sum, Finset.sum_eq_single j]
    · rw [map_mul, algebraMap_away_apply_eq_one _ (hε j), one_mul, hx]
    · intro l _ hlj
      rw [map_mul, ← one_mul (algebraMap R _ (ε l)), ← algebraMap_away_apply_eq_one _ (hε j), ← map_mul,
        horth j l (Ne.symm hlj), map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h

section ChartIso

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (𝓛 : A.Modules)
  {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) {m : ℕ} (ε : Fin m → R)

def chartIsoFam (j : Fin m) :
    (Scheme.Modules.pullback (chart f t ε j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅ ((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))).obj 𝓛) :=
  compCongrIso (chart f t ε j) (pullback.fst f t) (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t)) (chart_fst f t ε j) 𝓛

end ChartIso

open FermatProofs.S_AlgebraicGeometry_Polarisation_ThetaPt_exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one.AlgebraicGeometry.Polarisation.ThetaPtGlue (iSup_opensRange_piece_eq_top isOpenImmersion_piece opensRange_piece_inf_eq_bot)
theorem nonempty_schrodingerFrame_of_isIdempotentElem_of_sum_eq_one
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {R : Type} [CommRing R] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S))
    {m : ℕ} (ε : Fin m → R) (hε : ∀ j, IsIdempotentElem (ε j)) (hsum : ∑ j, ε j = 1)
    (horth : ∀ j l, j ≠ l → ε j * ε l = 0)
    (F : ∀ j, SchrodingerFrame f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) δ) :
    Nonempty (SchrodingerFrame f L 𝓛 t δ) := by
  classical
  obtain ⟨B, hB₁, hB₂, ⟨C⟩⟩ : ∃ B : ∀ j, pullback f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) ⟶ pullback f t,
      (∀ j, B j ≫ pullback.fst f t = pullback.fst f _) ∧
      (∀ j, B j ≫ pullback.snd f t =
        pullback.snd f _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j))))) ∧
      Nonempty (∀ j, (Scheme.Modules.pullback (B j)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
        (Scheme.Modules.pullback (pullback.fst f
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))).obj 𝓛) :=
    ⟨chart f t ε, chart_fst f t ε, chart_snd f t ε, ⟨chartIsoFam f 𝓛 t ε⟩⟩

  have hOI : ∀ j, IsOpenImmersion (B j) := fun j =>
    isOpenImmersion_piece f t ε (B) (hB₁) (hB₂) j
  have hcov : ⨆ j, (B j).opensRange = ⊤ :=
    iSup_opensRange_piece_eq_top f t ε (B) (hB₁) (hB₂) hsum
  have hdisj := opensRange_piece_inf_eq_bot f t ε (B) (hB₁) (hB₂) horth

  have ρ_smul : ∀ j (x : R) (s : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)),
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (baseScalar f t x • s) =
        baseScalar f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) (algebraMap R (Localization.Away (ε j)) x) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) s := by
    intro j x s
    rw [chartMap_smul, appTop_baseScalar f t _ (algebraMap R (Localization.Away (ε j))) (B j) (hB₂ j)]
  have ρ_sum : ∀ j (s : ((i : Fin g) → ZMod (δ i)) → Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)),
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (∑ h, s h) = ∑ h, chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (s h) :=
    fun j s => chartMap_sum ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) Finset.univ s
  have ρ_inj : ∀ s s' : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤),
      (∀ j, chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) s = chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) s') → s = s' :=
    eq_of_forall_chartMap_eq ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B) (C) hcov
  have ρ_surj : ∀ v : (∀ j, Γ(((Scheme.Modules.pullback (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t))).obj 𝓛), ⊤)), ∃ s : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤), ∀ j, chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) s = v j :=
    exists_forall_chartMap_eq ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B) (C) hcov hdisj
  have alg := algebraMap_pi_away_bijective ε hε hsum horth
  have hχ : ∀ (χ : AddChar ((i : Fin g) → ZMod (δ i)) R) j h,
      ((algebraMap R (Localization.Away (ε j))).toMonoidHom.compAddChar χ) h = algebraMap R (Localization.Away (ε j)) (χ h) := fun χ j h => rfl

  obtain ⟨σ, hσ⟩ : ∃ σ : ((i : Fin g) → ZMod (δ i)) → Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤), ∀ h j, chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (σ h) = (F j).σ h :=
    ⟨fun h => (ρ_surj fun j => (F j).σ h).choose, fun h j => (ρ_surj fun j => (F j).σ h).choose_spec j⟩

  have hglue := fun θ' : ∀ j, ThetaPt f L 𝓛 (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) =>
    AlgebraicGeometry.Polarisation.ThetaPt.exists_pt_eq_comp_act_eq_of_isIdempotentElem_of_sum_eq_one
      f L 𝓛 t ε hε hsum horth (B) (hB₁) (hB₂) (C) θ'
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ((i : Fin g) → ZMod (δ i)) → ThetaPt f L 𝓛 t, ∀ h (s s' : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)),
      (∀ j, ((F j).lift h).act ((C j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (B j) s)) =
        (C j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (B j) s')) → (Θ h).act s = s' :=
    ⟨fun h => (hglue fun j => (F j).lift h).choose, fun h => (hglue fun j => (F j).lift h).choose_spec.2.2⟩
  obtain ⟨η, hη⟩ : ∃ η : AddChar ((i : Fin g) → ZMod (δ i)) R → ThetaPt f L 𝓛 t, ∀ χ (s s' : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)),
      (∀ j, ((F j).dualLift ((algebraMap R (Localization.Away (ε j))).toMonoidHom.compAddChar χ)).act
          ((C j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (B j) s)) =
        (C j).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (B j) s')) → (η χ).act s = s' :=
    ⟨fun χ => (hglue fun j => (F j).dualLift ((algebraMap R (Localization.Away (ε j))).toMonoidHom.compAddChar χ)).choose,
      fun χ => (hglue fun j => (F j).dualLift ((algebraMap R (Localization.Away (ε j))).toMonoidHom.compAddChar χ)).choose_spec.2.2⟩

  have ρΦ : ∀ j (cf : ((i : Fin g) → ZMod (δ i)) → R),
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (∑ h, baseScalar f t (cf h) • σ h) =
        ∑ h, baseScalar f (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (ε j)))) ≫ t) (algebraMap R (Localization.Away (ε j)) (cf h)) • (F j).σ h := by
    intro j cf
    rw [ρ_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [ρ_smul, hσ]
  refine ⟨{ σ := σ, basis := ?_, lift := Θ, dualLift := η, lift_act := ?_, dualLift_act := ?_ }⟩
  ·
    constructor
    · intro c₁ c₂ h12
      have h12' : ∑ h, baseScalar f t (c₁ h) • σ h = ∑ h, baseScalar f t (c₂ h) • σ h := h12
      funext h
      apply alg.1
      funext j
      have hj := congrArg (chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j)) h12'
      rw [ρΦ, ρΦ] at hj
      exact congrFun ((F j).basis.1 hj) h
    · intro s
      have hcj := fun j => (F j).basis.2 (chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) s)
      obtain ⟨cf, hcf⟩ : ∃ cf : ((i : Fin g) → ZMod (δ i)) → R, ∀ h j, algebraMap R (Localization.Away (ε j)) (cf h) = (hcj j).choose h :=
        ⟨fun h => (alg.2 fun j => (hcj j).choose h).choose,
          fun h j => congrFun (alg.2 fun j => (hcj j).choose h).choose_spec j⟩
      refine ⟨cf, ρ_inj _ _ fun j => ?_⟩
      rw [ρΦ]
      refine Eq.trans ?_ (hcj j).choose_spec
      exact Finset.sum_congr rfl fun h _ => by rw [hcf]
  ·
    intro h h'
    apply hΘ
    intro j
    rw [← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (σ h'), ← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (σ (h + h')), hσ, hσ,
      (F j).lift_act]
  ·
    intro χ h
    apply hη
    intro j
    rw [← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (σ h), ← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (B j) (C j) (baseScalar f t (χ h) • σ h),
      hσ, (F j).dualLift_act, ρ_smul, hσ, hχ]

theorem faithfullyFlat_and_etale_pi_away
    {S : Type} [CommRing S] (S₁ : Type) [CommRing S₁] [Algebra S S₁] [Module.FaithfullyFlat S S₁] [Algebra.Etale S S₁]
    {m : ℕ} (r : Fin m → S₁) (hr : Ideal.span (Set.range r) = ⊤) :
    Module.FaithfullyFlat S (Π j, Localization.Away (r j)) ∧ Algebra.Etale S (Π j, Localization.Away (r j)) := by
  classical

  have hE₁ : ∀ j, Algebra.Etale S₁ (Localization.Away (r j)) := fun j =>
    Algebra.Etale.of_isLocalizationAway (r j)
  have hE : ∀ j, Algebra.Etale S (Localization.Away (r j)) := fun j => inferInstance
  have hEpi : Algebra.Etale S (Π j, Localization.Away (r j)) := inferInstance
  have hEpi₁ : Algebra.Etale S₁ (Π j, Localization.Away (r j)) := inferInstance

  have : Module.Flat S₁ (Π j, Localization.Away (r j)) := inferInstance

  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap S₁ (Π j, Localization.Away (r j)))) := by
    intro 𝔭
    have hj : ∃ j, r j ∉ 𝔭.asIdeal := by
      by_contra h
      push Not at h
      have hle : Ideal.span (Set.range r) ≤ 𝔭.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact h j)
      rw [hr, top_le_iff] at hle
      exact 𝔭.isPrime.ne_top hle
    obtain ⟨j, hj⟩ := hj
    have hmem : 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap S₁ (Localization.Away (r j)))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (r j)) (r j)]
      exact hj
    obtain ⟨q, hq⟩ := hmem
    refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun j => Localization.Away (r j)) j) q, ?_⟩
    have hcomp : (Pi.evalRingHom (fun j => Localization.Away (r j)) j).comp
        (algebraMap S₁ (Π j, Localization.Away (r j))) = algebraMap S₁ (Localization.Away (r j)) := by
      ext s; rfl
    rw [← hq, ← hcomp, PrimeSpectrum.comap_comp]
    rfl
  have hFF₁ : Module.FaithfullyFlat S₁ (Π j, Localization.Away (r j)) :=
    Module.FaithfullyFlat.of_comap_surjective hsurj
  exact ⟨Module.FaithfullyFlat.trans S S₁ (Π j, Localization.Away (r j)), hEpi⟩

theorem isLocalizationAway_single_eval {m : ℕ} (A : Fin m → Type) [∀ i, CommRing (A i)] (j : Fin m) :
    letI := (Pi.evalRingHom A j).toAlgebra
    IsLocalization.Away (Pi.single (M := A) j 1) (A j) := by
  classical
  let := (Pi.evalRingHom A j).toAlgebra
  refine IsLocalization.away_of_isIdempotentElem_of_mul ?_ ?_ ?_
  · show Pi.single (M := A) j 1 * Pi.single j 1 = Pi.single j 1
    rw [← Pi.single_mul, mul_one]
  · intro x y
    change x j = y j ↔ Pi.single (M := A) j 1 * x = Pi.single j 1 * y
    constructor
    · intro h
      funext i
      by_cases hij : i = j
      · subst hij; simp [h]
      · simp [hij]
    · intro h
      have := congrFun h j
      simpa using this
  · exact Function.surjective_eval j

theorem exists_ringEquiv_away_comp_eq
    {S : Type} [CommRing S] (S₁ : Type) [CommRing S₁] [Algebra S S₁] {m : ℕ} (r : Fin m → S₁) (j : Fin m) :
    ∃ ψ : Localization.Away (r j) ≃+*
        Localization.Away (Pi.single (M := fun i => Localization.Away (r i)) j 1),
      ψ.toRingHom.comp ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁)) =
        (algebraMap (Π i, Localization.Away (r i))
            (Localization.Away (Pi.single (M := fun i => Localization.Away (r i)) j 1))).comp
          (algebraMap S (Π i, Localization.Away (r i))) := by
  classical
  let alg : Algebra (Π i, Localization.Away (r i)) (Localization.Away (r j)) :=
    (Pi.evalRingHom (fun i => Localization.Away (r i)) j).toAlgebra
  have : IsLocalization.Away (Pi.single (M := fun i => Localization.Away (r i)) j 1) (Localization.Away (r j)) :=
    isLocalizationAway_single_eval (fun i => Localization.Away (r i)) j
  let ψ : Localization.Away (r j) ≃ₐ[Π i, Localization.Away (r i)]
      Localization.Away (Pi.single (M := fun i => Localization.Away (r i)) j 1) :=
    IsLocalization.algEquiv (Submonoid.powers (Pi.single (M := fun i => Localization.Away (r i)) j 1)) _ _
  refine ⟨ψ.toRingEquiv, ?_⟩
  ext s
  have h1 : (algebraMap S₁ (Localization.Away (r j))) (algebraMap S S₁ s) =
      algebraMap (Π i, Localization.Away (r i)) (Localization.Away (r j))
        (algebraMap S (Π i, Localization.Away (r i)) s) := by
    change _ = (algebraMap S (Π i, Localization.Away (r i)) s) j
    rw [Pi.algebraMap_apply]
    exact (IsScalarTower.algebraMap_apply S S₁ (Localization.Away (r j)) s).symm
  simp only [RingHom.coe_comp, Function.comp_apply]
  rw [h1]
  exact ψ.commutes _

section Idempotents

variable {m : ℕ} (A : Fin m → Type) [∀ j, CommRing (A j)]

theorem isIdempotentElem_single (j : Fin m) : IsIdempotentElem (Pi.single (M := A) j 1) := by
  classical
  exact (CompleteOrthogonalIdempotents.single A).idem j

theorem sum_single_eq_one : ∑ j, (Pi.single (M := A) j 1) = 1 := by
  classical
  exact (CompleteOrthogonalIdempotents.single A).complete

theorem single_mul_single_eq_zero (j l : Fin m) (hjl : j ≠ l) :
    Pi.single (M := A) j 1 * Pi.single (M := A) l 1 = 0 := by
  classical
  exact (CompleteOrthogonalIdempotents.single A).ortho hjl

end Idempotents

end AlgebraicGeometry.Polarisation.EtaleSchrodingerFrameOfCover

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Scheme.Hom.preimage_inf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Modules.restrictFunctor Scheme.Modules.Hom.id_app Scheme.Modules.restrictAdjunction IsOpenImmersion Scheme.Hom.comp_appTop Flat Scheme.Hom.opensRange_of_isIso Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules.pullbackPushforwardAdjunction Scheme.Hom.opensRange_comp_of_isIso Scheme.Modules Scheme.Hom.opensRange_pullbackFst Scheme.Modules.pullbackComp Scheme.ΓSpecIso"
namespace Polarisation
namespace TA
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
  (𝓛 : A.Modules) {R R' : Type} [CommRing R] [CommRing R']
  (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
  (ψ : R →+* R') (hr : Spec.map (CommRingCat.ofHom ψ) ≫ t = t')

def b : pullback f t' ⟶ pullback f t :=
  pullback.lift (pullback.fst f t' ≫ 𝟙 A) (pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ)) (by
    rw [Category.assoc, Category.id_comp, pullback.condition, Category.assoc, hr])

theorem b_fst : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' ≫ 𝟙 A := pullback.lift_fst _ _ _

theorem b_fst' : b f t t' ψ hr ≫ pullback.fst f t = pullback.fst f t' := by rw [b_fst, Category.comp_id]

theorem b_snd : b f t t' ψ hr ≫ pullback.snd f t = pullback.snd f t' ≫ Spec.map (CommRingCat.ofHom ψ) :=
  pullback.lift_snd _ _ _

def c : (Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) ≅
    (Scheme.Modules.pullback (pullback.fst f t')).obj 𝓛 :=
  (Scheme.Modules.pullbackComp (b f t t' ψ hr) _).app 𝓛 ≪≫ (Scheme.Modules.pullbackCongr (b_fst' f t t' ψ hr)).app 𝓛

theorem exists_monoidHom_transport :
    ∃ β : ThetaPt f L 𝓛 t →* ThetaPt f L 𝓛 t',
      (∀ θ, (β θ).pt.1 = Spec.map (CommRingCat.ofHom ψ) ≫ θ.pt.1) ∧
      (∀ θ (s : Γ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛, ⊤)),
        (β θ).act ((c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) s :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) =
          (c f 𝓛 t t' ψ hr).hom.app ⊤ (Scheme.Modules.pullbackLocalSection (b f t t' ψ hr) (θ.act s) :
            Γ((Scheme.Modules.pullback (b f t t' ψ hr)).obj ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤))) ∧
      (∀ v : Rˣ, β (ThetaPt.ofScalar v) = ThetaPt.ofScalar (Units.map (ψ : R →* R') v)) ∧
      (∀ w : Γ(pullback f t, ⊤)ˣ,
        β (ThetaPt.ofUnit w) = ThetaPt.ofUnit (Units.map ((b f t t' ψ hr).appTop.hom : _ →* _) w)) := by
  apply _root_.FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_levelLifts_of_rootedSymmetricOfType.AlgebraicGeometry.Polarisation.TA.exists_monoidHom_transport <;> assumption

end AlgebraicGeometry.Polarisation.TA

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec.map_comp Scheme.Modules.Hom.app_smul Surjective Scheme.Modules.pushforward Scheme.Modules.pullback Scheme.Hom Scheme.Hom.preimage_inf Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Spec.map Scheme.ΓSpecIso_inv_naturality Scheme Scheme.Modules.restrictFunctor Scheme.Modules.Hom.id_app Scheme.Modules.restrictAdjunction IsOpenImmersion Scheme.Hom.comp_appTop Flat Scheme.Hom.opensRange_of_isIso Scheme.Modules.pullbackCongr Spec.map_id Etale Scheme.Modules.pullbackPushforwardAdjunction Scheme.Hom.opensRange_comp_of_isIso Scheme.Modules Scheme.Hom.opensRange_pullbackFst Scheme.Modules.pullbackComp Scheme.ΓSpecIso"
namespace Polarisation
namespace EtaleSchrodingerFrameOfCover
p2m_open "AlgebraicGeometry.Polarisation AlgebraicGeometry"

section Single

variable {X : Scheme.{0}} (M : X.Modules) {Y : Scheme.{0}} (b : Y ⟶ X) [IsOpenImmersion b] {N : Y.Modules}
  (c : (Scheme.Modules.pullback b).obj M ≅ N)

include c in
theorem iSup_opensRange_const (hb : b.opensRange = ⊤) : ⨆ _ : Unit, b.opensRange = ⊤ := by
  rw [iSup_const]; exact hb

theorem eq_of_chartMap_eq (hb : b.opensRange = ⊤) (s s' : Γ(M, ⊤)) (h : chartMap M b c s = chartMap M b c s') :
    s = s' :=
  eq_of_forall_chartMap_eq M (fun _ : Unit => b) (N := fun _ => N) (fun _ => c) (iSup_opensRange_const M b c hb) s s'
    (fun _ => h)

theorem exists_chartMap_eq (hb : b.opensRange = ⊤) (v : Γ(N, ⊤)) : ∃ s : Γ(M, ⊤), chartMap M b c s = v := by
  obtain ⟨s, hs⟩ := exists_forall_chartMap_eq M (fun _ : Unit => b) (N := fun _ => N) (fun _ => c)
    (iSup_opensRange_const M b c hb) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => v)
  exact ⟨s, hs ()⟩

end Single

section TransportIso

variable {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S))
  {R R' : Type} [CommRing R] [CommRing R'] (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (ψ : R ≃+* R')

theorem specMap_symm_comp :
    Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) =
      𝟙 (Spec (CommRingCat.of R)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.symm_toRingHom_comp_toRingHom, CommRingCat.ofHom_id,
    Spec.map_id]

theorem specMap_comp_symm :
    Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) =
      𝟙 (Spec (CommRingCat.of R')) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, RingEquiv.toRingHom_comp_symm_toRingHom, CommRingCat.ofHom_id,
    Spec.map_id]

def binv : pullback f t ⟶ pullback f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) :=
  pullback.lift (pullback.fst f t) (pullback.snd f t ≫ Spec.map (CommRingCat.ofHom ψ.symm.toRingHom)) (by
    rw [Category.assoc, ← Category.assoc (Spec.map (CommRingCat.ofHom ψ.symm.toRingHom)), specMap_symm_comp,
      Category.id_comp]
    exact pullback.condition)

theorem binv_comp_pullback_fst : binv f t ψ ≫ pullback.fst f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) = pullback.fst f t := pullback.lift_fst _ _ _

theorem binv_comp_pullback_snd : binv f t ψ ≫ pullback.snd f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) =
    pullback.snd f t ≫ Spec.map (CommRingCat.ofHom ψ.symm.toRingHom) := pullback.lift_snd _ _ _

scoped instance isIso_b : IsIso (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) := by
  refine ⟨⟨binv f t ψ, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, binv_comp_pullback_fst, TA.b_fst, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, binv_comp_pullback_snd, ← Category.assoc, TA.b_snd, Category.assoc, specMap_comp_symm, Category.comp_id,
        Category.id_comp]
  · apply pullback.hom_ext
    · rw [Category.assoc, TA.b_fst, Category.comp_id, binv_comp_pullback_fst, Category.id_comp]
    · rw [Category.assoc, TA.b_snd, ← Category.assoc, binv_comp_pullback_snd, Category.assoc, specMap_symm_comp, Category.comp_id,
        Category.id_comp]

end TransportIso

theorem nonempty_schrodingerFrame_of_ringEquiv
    {S : Type} [CommRing S] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of S)) (L : RelativeGroupLaw S f)
    (𝓛 : A.Modules) {g : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {R R' : Type} [CommRing R] [CommRing R']
    (t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of S)) (t' : Spec (CommRingCat.of R') ⟶ Spec (CommRingCat.of S))
    (ψ : R ≃+* R') (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t = t')
    (F : SchrodingerFrame f L 𝓛 t δ) : Nonempty (SchrodingerFrame f L 𝓛 t' δ) := by
  classical
  subst hψ
  have hcov : (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl).opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
  obtain ⟨β, -, hβ, -, -⟩ := TA.exists_monoidHom_transport f L 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl

  have ρ_inj := eq_of_chartMap_eq ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) hcov
  have ρ_surj := exists_chartMap_eq ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) hcov
  have ρ_smul : ∀ (x : R) (s : Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤)),
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (baseScalar f t x • s) =
        baseScalar f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) (ψ.toRingHom x) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) s := by
    intro x s
    rw [chartMap_smul, appTop_baseScalar f t _ ψ.toRingHom (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.b_snd f t _ ψ.toRingHom rfl)]
  have ρ_sum : ∀ s : ((i : Fin g) → ZMod (δ i)) → Γ(((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛), ⊤),
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (∑ h, s h) = ∑ h, chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (s h) :=
    fun s => chartMap_sum ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) Finset.univ s
  have hψψ : ∀ y : R', ψ.toRingHom (ψ.symm y) = y := fun y => ψ.apply_symm_apply y
  have hχ : ∀ (χ' : AddChar ((i : Fin g) → ZMod (δ i)) R') h,
      ψ.toRingHom ((ψ.symm.toRingHom.toMonoidHom.compAddChar χ') h) = χ' h := fun χ' h => ψ.apply_symm_apply (χ' h)

  have ρΦ : ∀ cf : ((i : Fin g) → ZMod (δ i)) → R,
      chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (∑ h, baseScalar f t (cf h) • F.σ h) =
        ∑ h, baseScalar f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) (ψ.toRingHom (cf h)) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h) := by
    intro cf
    rw [ρ_sum]
    exact Finset.sum_congr rfl fun h _ => by rw [ρ_smul]
  refine ⟨{ σ := fun h => chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h)
            basis := ?_
            lift := fun h => β (F.lift h)
            dualLift := fun χ' => β (F.dualLift (ψ.symm.toRingHom.toMonoidHom.compAddChar χ'))
            lift_act := ?_
            dualLift_act := ?_ }⟩
  ·
    constructor
    · intro c₁ c₂ h12
      have h12' : ∑ h, baseScalar f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) (c₁ h) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h) =
          ∑ h, baseScalar f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) (c₂ h) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h) := h12
      have e : ∀ c' : ((i : Fin g) → ZMod (δ i)) → R', ∑ h, baseScalar f (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) (c' h) • chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h) =
          chartMap ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (∑ h, baseScalar f t (ψ.symm (c' h)) • F.σ h) := by
        intro c'
        rw [ρΦ]
        exact Finset.sum_congr rfl fun h _ => by rw [hψψ]
      rw [e, e] at h12'
      have h3 := F.basis.1 (ρ_inj _ _ h12')
      funext h
      have h4 : ψ.symm (c₁ h) = ψ.symm (c₂ h) := congrFun h3 h
      simpa using congrArg ψ h4
    · intro s'
      obtain ⟨s, hs⟩ := ρ_surj s'
      obtain ⟨cf, hcf⟩ := F.basis.2 s
      refine ⟨fun h => ψ.toRingHom (cf h), ?_⟩
      have hcf' : ∑ h, baseScalar f t (cf h) • F.σ h = s := hcf
      rw [← hs, ← hcf', ρΦ]
  ·
    intro h h'
    rw [chartMap_def, chartMap_def, hβ, F.lift_act]
  ·
    intro χ' h
    rw [chartMap_def, hβ, F.dualLift_act,
      ← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl)
        (baseScalar f t ((ψ.symm.toRingHom.toMonoidHom.compAddChar χ') h) • F.σ h),
      ← chartMap_def ((Scheme.Modules.pullback (pullback.fst f t)).obj 𝓛) (TA.b f t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (TA.c f 𝓛 t (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ t) ψ.toRingHom rfl) (F.σ h), ρ_smul, hχ]

end AlgebraicGeometry.Polarisation.EtaleSchrodingerFrameOfCover
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry.Polarisation FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry.Polarisation.EtaleSchrodingerFrameOfCover"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry.Polarisation"
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover.AlgebraicGeometry"

open AlgebraicGeometry.Polarisation.EtaleSchrodingerFrameOfCover

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_etale_schrodingerFrame_of_cover
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)]
    {S : Type} [CommRing S] (u : PolarisedAbelianScheme g d n S)
    (S₁ : Type) [CommRing S₁] [Algebra S S₁] [Module.FaithfullyFlat S S₁] [Algebra.Etale S S₁]
    (m : ℕ) (r : Fin m → S₁) (hr : Ideal.span (Set.range r) = ⊤)
    (F : ∀ j : Fin m, SchrodingerFrame u.f u.L u.pol (Spec.map (CommRingCat.ofHom ((algebraMap S₁ (Localization.Away (r j))).comp (algebraMap S S₁)))) δ) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'),
      Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      Nonempty (SchrodingerFrame u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S S'))) δ) := by
  classical
  obtain ⟨hff, het⟩ := faithfullyFlat_and_etale_pi_away (S := S) S₁ r hr
  refine ⟨(Π j, Localization.Away (r j)), inferInstance, inferInstance, hff, het, ?_⟩

  let e : Fin m → (Π j, Localization.Away (r j)) := fun j => Pi.single j 1

  have F' : ∀ j, Nonempty (SchrodingerFrame u.f u.L u.pol
      (Spec.map (CommRingCat.ofHom (algebraMap (Π j, Localization.Away (r j)) (Localization.Away (e j)))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap S (Π j, Localization.Away (r j))))) δ) := by
    intro j
    obtain ⟨ψ, hψ⟩ := exists_ringEquiv_away_comp_eq (S := S) S₁ r j
    refine nonempty_schrodingerFrame_of_ringEquiv u.f u.L u.pol δ _ _ ψ ?_ (F j)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun φ => Spec.map (CommRingCat.ofHom φ)) hψ

  exact nonempty_schrodingerFrame_of_isIdempotentElem_of_sum_eq_one u.f u.L u.pol δ _ e
    (isIdempotentElem_single _) (sum_single_eq_one _) (single_mul_single_eq_zero _) fun j => (F' j).some
end
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_faithfullyFlat_etale_schrodingerFrame_of_cover
end FermatProofs
namespace FermatProofs.S_AlgebraicGeometry_PolarisedAbelianScheme_exists_schrodingerFrame_of_rootedSymmetricOfType


open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation
open scoped BigOperators

theorem _root_.AlgebraicGeometry.PolarisedAbelianScheme.exists_schrodingerFrame_of_rootedSymmetricOfType
    {g d n : ℕ} (δ : Fin g → ℕ) [∀ i, NeZero (δ i)] (hδd : ∏ i, δ i = d)
    {S : Type} [CommRing S] (hd : IsUnit ((d : ℕ) : S))
    (u : PolarisedAbelianScheme g d n S) (hu : PolarisedAbelianScheme.RootedSymmetricOfType δ S u) :
    ∃ (S' : Type) (_ : CommRing S') (_ : Algebra S S'),
      Module.FaithfullyFlat S S' ∧ Algebra.Etale S S' ∧
      Nonempty (SchrodingerFrame u.f u.L u.pol (Spec.map (CommRingCat.ofHom (algebraMap S S'))) δ)  := by
  classical

  obtain ⟨S₁, _, _, hff, het, ζ, hζ, hζu, lift, dualLift, hl0, hlm, hd0, hdm, hH⟩ :=
    AlgebraicGeometry.PolarisedAbelianScheme.exists_levelLifts_of_rootedSymmetricOfType δ hδd hd u hu

  have hd₁ : IsUnit ((d : ℕ) : S₁) := by simpa using hd.map (algebraMap S S₁)
  obtain ⟨m, r, hr, hF⟩ := AlgebraicGeometry.PolarisedAbelianScheme.exists_cover_schrodingerFrame_of_levelLifts δ hδd u S₁ hd₁ ζ hζ hζu lift dualLift hl0 hlm hd0 hdm hH

  have := hff; have := het
  exact AlgebraicGeometry.PolarisedAbelianScheme.exists_faithfullyFlat_etale_schrodingerFrame_of_cover δ u S₁ m r hr (fun j => (hF j).some)
end S_AlgebraicGeometry_PolarisedAbelianScheme_exists_schrodingerFrame_of_rootedSymmetricOfType
end FermatProofs
