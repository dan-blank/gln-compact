import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.Defs
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BirigidifiedClasses
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.Statement
import Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.Localisation
import Reciprocity.RegularWeight.EtaleCohomology.UnitaryVanishing.GeometricData02
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.SubspaceProjections
import Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FullLocalisation
import Functoriality.SmallRank.HeckeAlgebras.UnitarySimilitude.CentralOperators
import Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Ampleness
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.PairingsIsogenyAdjoints
import Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.SpecialFibreModel
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.HomomorphismBaseChange
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.HomFunctorRepresentable
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.ClosedSubschemeCriterion
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectDescent
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.LocalTheorem
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.ObjectsAtPoints
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.Main
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyKernelClosed
import Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.GraphClosureQuasiFinite
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.IsogenyQuasiInverse
import Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.HodgeBundleFrames
import Functoriality.SmallRank.ModuliSpaces.IntegralModels.PointsBaseChange
import Functoriality.SmallRank.ModuliSpaces.IntegralModels.StrictlyHenselianRings
import Functoriality.SmallRank.Schemes.Correspondences.ResidueFieldsFiniteFibres
import Functoriality.SmallRank.Schemes.Correspondences.RationalPointsReducedSubschemes
import Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Reciprocity.RegularWeight.ModuliSpaces.Correspondences.PointTransport
import Functoriality.SmallRank.ModuliSpaces.UnitaryCorrespondences.FrobeniusFinite
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.InfiniteLevelPoints
import Reciprocity.RegularWeight.ModuliSpaces.ExtremeCell.OrdinaryLocus
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.AbelianSchemes
import Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Reciprocity.RegularWeight.AbelianVarieties.LocalTheory.OrdinaryCMPoints
import Reciprocity.RegularWeight.ModuliSpaces.HeckeMaps.IsogenyGoodReduction
import Reciprocity.RegularWeight.ModuliSpaces.PELModuli.TowerPoints
import Reciprocity.RegularWeight.ModuliSpaces.AutomorphyFactor.CocycleData
import Functoriality.SmallRank.EtaleCohomology.Duality.QuasiFiniteGenericSplitting
import Reciprocity.RegularWeight.HeckeAlgebras.OrdinaryCount.StandardFlag
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.MultiplierConditionClosed
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl
variable {R : Type} [CommRing R] {g : ℕ}
def multCl {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) : Pic (pullback X.f X.f) :=
  bil c' (Hom.app f _ (p1 X)) (Hom.app f _ (p2 X)) - m • bil c (p1 X) (p2 X)
theorem pullback_multiplierClass {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) {T : SmallScheme₄}
    {t : T ⟶ Sp R} (x y : X.Pt t) :
    pbc (pair x y) (multCl c c' f m) = bil c' (Hom.app f _ x) (Hom.app f _ y) - m • bil c x y := by
  rw [multCl, map_sub, map_nsmul, picPullback_bil_eq_bil_res _ (pair_over x y), picPullback_bil_eq_bil_res _ (pair_over x y), ← Hom.app_res,
    ← Hom.app_res, res_pair_p1, res_pair_p2]
theorem isBirigidified_multCl {X Y : AbS R g} (c : Pic X.A) (c' : Pic Y.A) (f : Hom X Y) (m : ℕ) :
    IsBirigidified (multCl c c' f m) := fun T t x => by simp [pullback_multiplierClass]
theorem mult_iff {S : Type} [CommRing S] {φ : R →+* S} {X Y : AbS R g} {X' Y' : AbS S g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC φ X X' gX) (hY : IsBC φ Y Y' gY) {c : Pic X.A} {c' : Pic Y.A} {d : Pic X'.A}
    {d' : Pic Y'.A} (hd : pbc gX c - d ∈ Loc X'.f) (hd' : pbc gY c' - d' ∈ Loc Y'.f) {f : Hom X Y}
    {f' : Hom X' Y'} (ef : Hom.m f' ≫ gY = gX ≫ Hom.m f) (m : ℕ) :
    Mult d d' f' m ↔ TrivOn (multCl c c' f m) φ := by
  rw [trivOn_iff hX, eq_zero_iff_pair]
  have k : ∀ {Z : AbS R g} {Z' : AbS S g} {gZ : Z'.A ⟶ Z.A} (hZ : IsBC φ Z Z' gZ) {e : Pic Z.A} {e' : Pic Z'.A},
      pbc gZ e - e' ∈ Loc Z'.f → ∀ (T : SmallScheme₄) (t : T ⟶ Sp S) (x y : Z'.Pt t),
      bil e' x y = bil e (push hZ t x) (push hZ t y) := by
    intro Z Z' gZ hZ e e' he T t x y
    rw [← bil_push, eq_comm, ← sub_eq_zero, ← bil_sub]; exact bil_of_mem_loc he x y
  have kf : ∀ (T : SmallScheme₄) (t : T ⟶ Sp S) (x : X'.Pt t), push hY t (Hom.app f' t x) = Hom.app f _ (push hX t x) :=
    fun T t x => Subtype.ext (by
      show (x.1 ≫ Hom.m f') ≫ gY = (x.1 ≫ gX) ≫ Hom.m f
      rw [Category.assoc, ef, Category.assoc])
  simp only [Mult, picPullback_comp, pair_g2, pullback_multiplierClass, sub_eq_zero, k hX hd, k hY hd', kf]
end IwahoriModel.MultiplierConditionClosed
namespace IwahoriModel.IsogenyCorrespondence
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.Cl
theorem multiplierConditionClosed_holds : MultiplierConditionClosed₂ := by
  intro k _ _ D i i' R _ m T _ _ s u u' φ
  obtain ⟨I, hI⟩ := exists_ideal (MultiplierConditionClosed.isBirigidified_multCl (pcl u) (pcl u') φ m)
  refine ⟨I, fun A _ σ v v' gv gv' φ' hv hv' hφ => ?_⟩
  rw [← hI A σ]
  exact MultiplierConditionClosed.mult_iff hv.1 hv'.1
    ((locIso_iff _ (invertible_pullback gv u.u.pol_isInvertible) v.u.pol_isInvertible).1 hv.2.2.1)
    ((locIso_iff _ (invertible_pullback gv' u'.u.pol_isInvertible) v'.u.pol_isInvertible).1 hv'.2.2.1) hφ m
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField IsLocalRing
noncomputable section
namespace IwahoriModel.ModuliPoints.FrobeniusClosedPointReduction
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS Inv tp IsOrderLinearHom orderActionOnPoints IsFrob KEq HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel _root_.IwahoriModel.SG _root_.IwahoriModel.IsogenyCorrespondence
variable (c : Cy)
instance algk : IsAlgClosed c.κ := EtaleCohomologyTheory.Trait.cl' (O := c.𝒪) (K := c.Ω)
variable {c}
variable {w : c.D.I} {E : Type} [Field E] [NumberField E] {v : AutomorphyLiftingStatement.Pl E}
theorem red_smooth {κ : Type} [Field κ] {Y : SmallScheme₄} (f : Y ⟶ Sp κ) (hs : Smooth f) : IsReduced Y := by
  have : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
    have h1 := hs.smooth_appLE (isAffineOpen_top (Sp κ)) hW (le_top : W ≤ f ⁻¹ᵁ ⊤)
    have h2 := (RingHom.Smooth.of_bijective (f := (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)
      (Scheme.ΓSpecIso (CommRingCat.of κ)).commRingCatIsoToRingEquiv.symm.bijective).comp h1
    let := RingHom.toAlgebra ((f.appLE ⊤ W (le_top : W ≤ f ⁻¹ᵁ ⊤)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom)
    have sm : Algebra.Smooth κ Γ(Y, W) := h2
    let := TopCat.Presheaf.algebra_section_stalk Y.presheaf (⟨x, hx⟩ : W)
    have := hW.isLocalization_stalk ⟨x, hx⟩
    have := (Algebra.Smooth.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime κ Γ(Y, W)
      (hW.primeIdealOf ⟨x, hx⟩).asIdeal (Y.presheaf.stalk x)).1
    infer_instance
  exact isReduced_of_isReduced_stalk Y
end IwahoriModel.ModuliPoints.FrobeniusClosedPointReduction
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped MonoidalCategory
noncomputable section
namespace IwahoriModel.GlobalSectionsBound
open _root_.MiddleDegreeVanishing.AbelianHomFunctor (hZero)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.SG _root_.IwahoriModel.SG.Md
open _root_.UnitaryShimuraModels.Md (Sys rm specMap_ringHomOfSpec eq_of_specMap_eq₄ chi chi_le eulerChar_tensorPower eulerChar_eq_geomFibreH0Finrank smoothOfRelativeDimension_structureMap)
theorem hh2_le {κ : Type} [Field κ] [IsAlgClosed κ] {g : ℕ} {X Y : AbS κ g} {L : X.A.Modules} {M : Y.A.Modules}
    (hL : Inv L) (hM : Inv M) (hv : Scheme.Modules.ClosedImmersionBySections L X.f)
    (hv' : Scheme.Modules.ClosedImmersionBySections M Y.f) {d : ℕ}
    (hd : Scheme.Modules.geomFibreH0Finrank X.f L κ (RingHom.id κ) = d) {φ : Hom X Y} {m : ℕ}
    (hm : Mult (cl L hL) (cl M hM) φ m) : hZero L M φ ≤ d * (1 + m) ^ g := by
  have := smoothOfRelativeDimension_structureMap X
  obtain ⟨𝒰, -⟩ := AbelianSchemePropertyBundle.exists_orderedAffineCover_card_eq κ X.f X.bundle g
  have hN := inv_tensor hL (invertible_pullback (Hom.m φ) hM)
  have hCI : Scheme.Modules.ClosedImmersionBySections (L ⊗ pb (Hom.m φ) M) X.f := by
    obtain ⟨N, 𝔓, -⟩ := id hv'
    obtain ⟨𝔓', -, -⟩ :=
      Scheme.Modules.ProjPresentation.exists_projPresentation_pullback_sigma_eq_toProj_eq (Hom.m φ) 𝔓
    exact hv.tensor_of_projPresentation_monoidalV2 (Hom.over φ ▸ 𝔓')
  have c1 : chi X 𝒰 _ = hZero L M φ := eulerChar_eq_geomFibreH0Finrank X 𝒰 hN hCI
  have p1 : 0 < hZero L M φ := X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hN hCI κ _
  have p2 : 0 < d := hd ▸ X.bundle.geomFibreH0Finrank_pos_of_closedImmersionBySections _ _ hL hv κ _
  have c2 : ∀ n, chi X 𝒰 (tp L n) = (d * n ^ g : ℕ) := fun n => by
    rw [eulerChar_tensorPower X 𝒰 hL, eulerChar_eq_geomFibreH0Finrank X 𝒰 hL hv, hd]; push_cast; rfl
  have k1 : ∀ {T : SmallScheme₄} {t : T ⟶ Sp κ} (y x : X.Pt t),
      bil (cl _ hN) y x = (1 + m) • bil (cl L hL) y x := fun {T t} y x => by
    rw [cl_tensor hL (invertible_pullback _ hM), cl_pullback₂ _ hM, bil_add, bil_picPullback_eq_bil_app, hm T t y x, add_smul, one_smul]
  have := chi_le X 𝒰 hN (invertible_tensorPower hL (1 + m)) (by rw [c1]; exact_mod_cast p1.ne') (by rw [c2]; positivity)
    fun T t x hx y => by
      have h2 := hx T (𝟙 T) (Pt.res X (𝟙 T) rfl y)
      rw [← picPullback_bil_eq_bil_res, picPullback_id] at h2
      rw [cl_tensorPower hL, bil_nsmul, ← k1, h2]
  rw [c1, c2] at this
  exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]
theorem exists_baseChange_of_point_eq (ob : IwahoriModel.SG.ObjectBaseChange₂) (S : IwahoriModel.SG.Mod i R) {T T' : Type} [CommRing T] [CommRing T'] (s : R →+* T) (ψ : T →+* T')
    (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i T') (h : S.pt (ψ.comp s) u' = spm ψ ≫ S.pt s u) : ∃ a, NaiveObjectBaseChange ψ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' ψ).1 i u
  obtain ⟨θ, hθ⟩ := NaiveObjectBaseChange.iso_iff.1 ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s ψ u v a ha).symm))
  have hab : NaiveObjectBaseChange ψ u v a := ⟨⟨ha.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso ha.2.2.1, ha.2.2.2.1⟩, ha.2.1, ha.2.2.2.2⟩
  exact ⟨_, hab.comp hθ (RingHom.id_comp _)⟩
section
variable {B : SmallScheme₄} (S : IwahoriModel.SG.Mod i R) (c : B ⟶ S.M) {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T'']
def strOf (x : Sp T ⟶ B) : R →+* T := rm (x ≫ c ≫ S.π)
theorem sOf_w (x : Sp T ⟶ B) : spm (strOf S c x) = x ≫ c ≫ S.π := specMap_ringHomOfSpec _
theorem sOf_comp (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    strOf S c x' = ψ.comp (strOf S c x) :=
  eq_of_specMap_eq₄ (by rw [_root_.UnitaryShimuraModels.Md.specMap_ringHom_comp₂, sOf_w, sOf_w, ← h, Category.assoc])
theorem ex_obj (x : Sp T ⟶ B) : ∃ w, S.pt (strOf S c x) w = x ≫ c :=
  S.pt_surj (strOf S c x) (x ≫ c) (by rw [Category.assoc, sOf_w])
def objOf (x : Sp T ⟶ B) : IwahoriModel.SG.NaiveModuliObject i T := (ex_obj S c x).choose
theorem wOf_pt (x : Sp T ⟶ B) : S.pt (strOf S c x) (objOf S c x) = x ≫ c := (ex_obj S c x).choose_spec
variable {S c}
theorem exists_baseChange_objOf (ob : IwahoriModel.SG.ObjectBaseChange₂) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    ∃ a, NaiveObjectBaseChange ψ (objOf S c x) (objOf S c x') a :=
  exists_baseChange_of_point_eq ob S (strOf S c x) ψ _ _ (by rw [← sOf_comp S c ψ h, wOf_pt, wOf_pt, ← h, Category.assoc])
def wCmp (ob : IwahoriModel.SG.ObjectBaseChange₂) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    (objOf S c x').X.A ⟶ (objOf S c x).X.A := (exists_baseChange_objOf ob ψ h).choose
theorem baseChange_objOf_comparison (ob : IwahoriModel.SG.ObjectBaseChange₂) (ψ : T →+* T') {x : Sp T ⟶ B} {x' : Sp T' ⟶ B} (h : spm ψ ≫ x = x') :
    NaiveObjectBaseChange ψ (objOf S c x) (objOf S c x') (wCmp ob ψ h) := (exists_baseChange_objOf ob ψ h).choose_spec
theorem isUnit_level_of_ringHom (un : IsUnit (i.n : R)) (s : R →+* T) : IsUnit (i.n : T) := by
  simpa using un.map s
variable (S c) in
def wSys (ob : IwahoriModel.SG.ObjectBaseChange₂) (un : IsUnit (i.n : R)) : Sys B D.g (i.t ^ D.g - 1 + 1) where
  X x := (objOf S c x).X
  L x := (objOf S c x).u.pol
  inv x := (objOf S c x).u.pol_isInvertible
  va x := (objOf S c x).u.pol_veryAmple
  h0 x := (objOf S c x).u.pol_finrank
  gm ψ _ _ h := wCmp ob ψ h
  bc ψ _ _ h := (baseChange_objOf_comparison ob ψ h).b.bc
  localIso ψ _ _ h := (baseChange_objOf_comparison ob ψ h).b.li
  gm_id {_ _ x} h := (baseChange_objOf_comparison ob _ h).b.uniq i.hn (isUnit_level_of_ringHom un (strOf S c x)) (BCL.refl _)
  gm_comp ψ ψ' _ _ x'' h h' h'' := ((baseChange_objOf_comparison ob ψ h).b.comp (baseChange_objOf_comparison ob ψ' h').b rfl).uniq i.hn
    (isUnit_level_of_ringHom un (strOf S c x'')) (baseChange_objOf_comparison ob _ h'').b
end
end IwahoriModel.GlobalSectionsBound
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
noncomputable section
namespace IwahoriModel.MultiplierGluing
open _root_.MiddleDegreeVanishing.AbelianHomFunctor (HomomorphismFunctor baseChangeHom_comm bcHom hom_fin)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.UnitaryShimuraModels.Md _root_.IwahoriModel.MultiplierConditionClosed
variable {R : Type} [CommRing R] {g d d' : ℕ}
theorem multiplier_baseChange₂ {S : Type} [CommRing S] {φ : R →+* S} {X Y : AbS R g} {X' Y' : AbS S g} {gX : X'.A ⟶ X.A}
    {gY : Y'.A ⟶ Y.A} (hX : IsBC φ X X' gX) (hY : IsBC φ Y Y' gY) {c : Pic X.A} {c' : Pic Y.A} {e : Pic X'.A}
    {e' : Pic Y'.A} (hd : pbc gX c - e ∈ Loc X'.f) (hd' : pbc gY c' - e' ∈ Loc Y'.f) {f : Hom X Y}
    {f' : Hom X' Y'} (ef : Hom.m f' ≫ gY = gX ≫ Hom.m f) {m : ℕ} (h : Mult c c' f m) : Mult e e' f' m := by
  rw [mult_iff hX hY hd hd' ef m]
  have h0 : multCl c c' f m = 0 := trivOn_id ((mult_iff (IsBC.id X) (IsBC.id Y) (d := c) (d' := c')
    (by simp [picPullback_id]) (by simp [picPullback_id]) (f' := f) (by simp) m).1 h)
  intro T t t' _ x y
  rw [h0, map_zero]
def MultiplierHomFunctor {S : SmallScheme₄} (bh : HomBaseChange) (Y : Sys S g d) (Y' : Sys S g d') (m : ℕ) : Fn S :=
  (HomomorphismFunctor bh Y Y').sub (fun {_ _ x} (φ : Hom (Y.X x) (Y'.X x)) => Mult (cl _ (Y.inv x)) (cl _ (Y'.inv x)) φ m)
    fun ψ _ _ h a ha => multiplier_baseChange₂ (Y.bc ψ h) (Y'.bc ψ h) (Y.localIso ψ h) (Y'.localIso ψ h) (baseChangeHom_comm bh _ _ a) ha
theorem mult_fin (bh : HomBaseChange) [IsNoetherianRing R] (Y : Sys (Sp R) g d) (Y' : Sys (Sp R) g d') (m : ℕ) :
    FinRep (MultiplierHomFunctor bh Y Y' m) := by
  obtain ⟨P, hP, hfin, hbd⟩ := hom_fin bh Y Y' (d * (1 + m) ^ g)
  have bd : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ Sp R} (p : (MultiplierHomFunctor bh Y Y' m).obj x), P (s := x) p.1 :=
    fun {T _ x} p => hbd x p.1 fun κ _ _ ψ => GlobalSectionsBound.hh2_le (Y.inv _) (Y'.inv _) (Y.va _) (Y'.va _)
      (Y.h0 _ κ (RingHom.id κ)) (multiplier_baseChange₂ (Y.bc ψ rfl) (Y'.bc ψ rfl) (Y.localIso ψ rfl) (Y'.localIso ψ rfl)
        (baseChangeHom_comm bh _ _ p.1) p.2)
  refine hfin.closed (G' := MultiplierHomFunctor bh Y Y' m) (fun p => ⟨p.1, bd p⟩)
    (fun _ _ _ _ _ => rfl) (fun p p' e => Subtype.ext (Subtype.mk.inj e)) fun {T _ x} q => ?_
  obtain ⟨I, hI⟩ := exists_ideal (isBirigidified_multCl (cl _ (Y.inv x)) (cl _ (Y'.inv x)) q.1 m)
  refine ⟨I, fun {T' _} ψ x' h => ?_⟩
  rw [← hI T' ψ, ← mult_iff (Y.bc ψ h) (Y'.bc ψ h) (Y.localIso ψ h) (Y'.localIso ψ h) (baseChangeHom_comm bh _ _ q.1) m]
  constructor
  · rintro ⟨b, hb⟩
    have e : b.1 = bcHom bh (Y.bc ψ h) (Y'.bc ψ h) q.1 := congrArg Subtype.val hb
    exact e ▸ b.2
  · intro hm
    exact ⟨⟨bcHom bh (Y.bc ψ h) (Y'.bc ψ h) q.1, hm⟩, rfl⟩
theorem factor' {M : SmallScheme₄} [IsNoetherianRing R] (π : M ⟶ Sp R) [LocallyOfFinitePresentation π] {T : Type}
    [CommRing T] (x : Sp T ⟶ M) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsNoetherianRing A) (σ : Sp T ⟶ Sp A) (y : Sp A ⟶ M), σ ≫ y = x := by
  let _ := (rm (x ≫ π)).toAlgebra
  obtain ⟨hc⟩ := FGSubalgebra.nonempty_isLimit_specCone R T
  obtain ⟨A, y, hy, -⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    (FGSubalgebra.specDiagram R T) (FGSubalgebra.specOver R T) π _ hc x
    ((FGSubalgebra.specCone_π_comp_specOver R T).trans (congrArg _ (specMap_ringHomOfSpec (x ≫ π))))
  have : Algebra.FiniteType R A.unop.1 := (Subalgebra.fg_iff_finiteType _).1 A.unop.2
  exact ⟨A.unop.1, inferInstance, Algebra.FiniteType.isNoetherianRing R _, _, y, hy⟩
theorem mult_glue (bh : HomBaseChange) [IsNoetherianRing R] {M : SmallScheme₄} (π : M ⟶ Sp R) [LocallyOfFinitePresentation π]
    (Y : Sys M g d) (Y' : Sys M g d') (m : ℕ) : FinRep (MultiplierHomFunctor bh Y Y' m) :=
  glue _ fun T _ x => by
    obtain ⟨A, _, _, σ, y, rfl⟩ := factor' π x
    exact FinRep.loc_loc (G := MultiplierHomFunctor bh Y Y' m) (mult_fin bh (Y.loc y) (Y'.loc y) m) σ
end IwahoriModel.MultiplierGluing
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.HomomorphismTransport
open _root_.MiddleDegreeVanishing.AbelianHomFunctor (baseChangeHom_comm bcHom hom_ext)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.SG.Md _root_.IwahoriModel.GlobalSectionsBound _root_.IwahoriModel.MultiplierGluing
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i i' : IwahoriModel.SG.Lev D}
variable {T T' : Type} [CommRing T] [CommRing T']
theorem levelBaseChange_of_objBaseChange {σ : T →+* T'} {u : IwahoriModel.SG.NaiveModuliObject i T} {v : IwahoriModel.SG.NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : NaiveObjectBaseChange σ u v g) :
    IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ u v g :=
  ⟨h.b.bc, h.ι, (locIso_iff _ (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).2 h.b.li, h.b.P, h.Q⟩
theorem objBaseChange_of_levelBaseChange {σ : T →+* T'} {u : IwahoriModel.SG.NaiveModuliObject i T} {v : IwahoriModel.SG.NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A}
    (h : IsogenyCorrespondence.IsBaseChangeUpToLocallyTrivial σ u v g) : NaiveObjectBaseChange σ u v g :=
  ⟨⟨h.1, (locIso_iff _ (invertible_pullback _ u.u.pol_isInvertible) v.u.pol_isInvertible).1 h.2.2.1, h.2.2.2.1⟩, h.2.1,
    h.2.2.2.2⟩
theorem objBaseChange_cancel {σ : T →+* T'} {u : IwahoriModel.SG.NaiveModuliObject i T} {v₀ v : IwahoriModel.SG.NaiveModuliObject i T'} {a : v₀.X.A ⟶ u.X.A}
    {c : v.X.A ⟶ u.X.A} (h : NaiveObjectBaseChange σ u v₀ a) (h' : NaiveObjectBaseChange σ u v c) : ∃ b, b ≫ a = c ∧ NaiveObjectBaseChange (RingHom.id T') v₀ v b := by
  obtain ⟨b, e, hb⟩ := h.b.cancel h'.b (RingHom.id_comp σ)
  obtain ⟨-, w, -⟩ := isBaseChange_id_iff.1 hb.bc
  refine ⟨b, e, hb, fun d => h.b.bc.pb.hom_ext ?_ ?_, fun j => h.b.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, e, h'.ι, Category.assoc, h.ι, ← Category.assoc, e]
  · rw [Category.assoc, w, Category.assoc, Hom.over (End.h (v₀.ι d)), w, Hom.over (End.h (v.ι d))]
  · rw [Category.assoc, e, h'.Q, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp, h.Q]
  · rw [Category.assoc, w, (v.Q j).2, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp, (v₀.Q j).2]
theorem point_eq_of_objBaseChange {R : Type} [CommRing R] (ob : IwahoriModel.SG.ObjectBaseChange₂) (S : IwahoriModel.SG.Mod i R) (s : R →+* T) {σ : T →+* T'}
    {u : IwahoriModel.SG.NaiveModuliObject i T} {v : IwahoriModel.SG.NaiveModuliObject i T'} {g : v.X.A ⟶ u.X.A} (h : NaiveObjectBaseChange σ u v g) :
    S.pt (σ.comp s) v = spm σ ≫ S.pt s u := by
  obtain ⟨v₀, a, ha⟩ := (ob k D T T' σ).1 i u
  have hab : NaiveObjectBaseChange σ u v₀ a := ⟨⟨ha.1, _root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.picClass_sub_mem_of_pullback_iso ha.2.2.1, ha.2.2.2.1⟩, ha.2.1, ha.2.2.2.2⟩
  obtain ⟨b, -, hb⟩ := objBaseChange_cancel hab h
  exact ((S.pt_iff _ v v₀).2 (NaiveObjectBaseChange.iso_iff.2 ⟨b, hb⟩)).trans (S.pt_bc s σ u v₀ a ha)
theorem objBaseChange_id_inverse (hu : IsUnit (i.n : T)) {u v : IwahoriModel.SG.NaiveModuliObject i T} {g : v.X.A ⟶ u.X.A} {b : u.X.A ⟶ v.X.A}
    (hg : NaiveObjectBaseChange (RingHom.id T) u v g) (hb : NaiveObjectBaseChange (RingHom.id T) v u b) : b ≫ g = 𝟙 _ ∧ g ≫ b = 𝟙 _ :=
  ⟨(hg.comp hb (RingHom.id_comp _)).b.uniq i.hn hu (_root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl _),
    (hb.comp hg (RingHom.id_comp _)).b.uniq i.hn hu (_root_.UnitaryShimuraModels.Md.PolarisedLocalBaseChange.refl _)⟩
theorem transport (bh : HomBaseChange) (hu : IsUnit (i.n : T)) (hu' : IsUnit (i'.n : T)) {u v : IwahoriModel.SG.NaiveModuliObject i T}
    {u' v' : IwahoriModel.SG.NaiveModuliObject i' T} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : NaiveObjectBaseChange (RingHom.id T) u v g)
    (hg' : NaiveObjectBaseChange (RingHom.id T) u' v' g') (a : Hom v.X v'.X) : ∃ φ : Hom u.X u'.X, Hom.m a ≫ g' = g ≫ Hom.m φ := by
  obtain ⟨b, hb⟩ := hg.symm
  obtain ⟨b', hb'⟩ := hg'.symm
  obtain ⟨e1, e2⟩ := objBaseChange_id_inverse hu hg hb
  obtain ⟨e3, -⟩ := objBaseChange_id_inverse hu' hg' hb'
  refine ⟨bcHom bh hb.b.bc hb'.b.bc a, ?_⟩
  have h := baseChangeHom_comm bh hb.b.bc hb'.b.bc a
  have h2 : Hom.m (bcHom bh hb.b.bc hb'.b.bc a) = b ≫ Hom.m a ≫ g' := by
    rw [← Category.assoc, ← h, Category.assoc, e3, Category.comp_id]
  rw [h2, ← Category.assoc, e2, Category.id_comp]
section
variable {R : Type} [CommRing R] (P : IsogenyCorrespondence.ObjectHomProperty i i' R) (hP : IsogenyCorrespondence.ObjectHomProperty.Closed P)
include hP
theorem trans_P [IsNoetherianRing T] (s : R →+* T) {u v : IwahoriModel.SG.NaiveModuliObject i T} {u' v' : IwahoriModel.SG.NaiveModuliObject i' T}
    {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : NaiveObjectBaseChange (RingHom.id T) u v g) (hg' : NaiveObjectBaseChange (RingHom.id T) u' v' g')
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (e : Hom.m φ' ≫ g' = g ≫ Hom.m φ) :
    P T s u u' φ ↔ P T s v v' φ' := by
  obtain ⟨J, hJ⟩ := hP T s u u' φ
  have e1 := hJ T (RingHom.id T) u u' (𝟙 _) (𝟙 _) φ (levelBaseChange_of_objBaseChange (NaiveObjectBaseChange.refl u)) (levelBaseChange_of_objBaseChange (NaiveObjectBaseChange.refl u')) (by simp)
  have e2 := hJ T (RingHom.id T) v v' g g' φ' (levelBaseChange_of_objBaseChange hg) (levelBaseChange_of_objBaseChange hg') e
  rw [RingHom.id_comp] at e1 e2
  exact e1.trans e2.symm
end
end IwahoriModel.HomomorphismTransport
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.BaseProductRelation
open _root_.MiddleDegreeVanishing.AbelianHomFunctor (baseChangeHom_comm bcHom hom_ext)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.SG.Md _root_.IwahoriModel.GlobalSectionsBound _root_.IwahoriModel.MultiplierGluing _root_.IwahoriModel.HomomorphismTransport
variable {k : Type} [Field k] [NumberField k] {D : IwahoriModel.SG.Dat k} {i i' : IwahoriModel.SG.Lev D} {R : Type} [CommRing R]
variable {T T' : Type} [CommRing T] [CommRing T']
variable (S : IwahoriModel.SG.Mod i R) (S' : IwahoriModel.SG.Mod i' R)
abbrev BaseProd : SmallScheme₄ := pullback S'.π S.π
abbrev prjTwo : BaseProd S S' ⟶ S.M := pullback.snd _ _
abbrev prjTwo' : BaseProd S S' ⟶ S'.M := pullback.fst _ _
def ptPair (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) : Sp T ⟶ BaseProd S S' :=
  pullback.lift (S'.pt s u') (S.pt s u) (by rw [S'.pt_over, S.pt_over])
variable {S S'}
theorem pointPair_comp_fst (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) : ptPair S S' s u u' ≫ prjTwo S S' = S.pt s u :=
  pullback.lift_snd _ _ _
theorem pointPair_comp_snd (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) :
    ptPair S S' s u u' ≫ prjTwo' S S' = S'.pt s u' := pullback.lift_fst _ _ _
theorem structureHom_pointPair (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) :
    strOf S (prjTwo S S') (ptPair S S' s u u') = s :=
  _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [sOf_w, ← Category.assoc, pointPair_comp_fst, S.pt_over])
theorem sOf_xs' (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) :
    strOf S' (prjTwo' S S') (ptPair S S' s u u') = s :=
  _root_.UnitaryShimuraModels.Md.eq_of_specMap_eq₄ (by rw [sOf_w, ← Category.assoc, pointPair_comp_snd, S'.pt_over])
theorem exists_baseChange_pointPair_fst (ob : IwahoriModel.SG.ObjectBaseChange₂) (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) :
    ∃ g, NaiveObjectBaseChange (RingHom.id T) u (objOf S (prjTwo S S') (ptPair S S' s u u')) g :=
  exists_baseChange_of_point_eq ob S s (RingHom.id T) _ _ (by
    rw [RingHom.id_comp, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
    have := wOf_pt S (prjTwo S S') (ptPair S S' s u u')
    rwa [structureHom_pointPair, pointPair_comp_fst] at this)
theorem exists_baseChange_pointPair_snd (ob : IwahoriModel.SG.ObjectBaseChange₂) (s : R →+* T) (u : IwahoriModel.SG.NaiveModuliObject i T) (u' : IwahoriModel.SG.NaiveModuliObject i' T) :
    ∃ g, NaiveObjectBaseChange (RingHom.id T) u' (objOf S' (prjTwo' S S') (ptPair S S' s u u')) g :=
  exists_baseChange_of_point_eq ob S' s (RingHom.id T) _ _ (by
    rw [RingHom.id_comp, _root_.UnitaryShimuraModels.Md.specMap_ringHom_id₆, Category.id_comp]
    have := wOf_pt S' (prjTwo' S S') (ptPair S S' s u u')
    rwa [sOf_xs', pointPair_comp_snd] at this)
variable (S S') (ob : IwahoriModel.SG.ObjectBaseChange₂) (bh : HomBaseChange) (un : IsUnit (i.n : R)) (un' : IsUnit (i'.n : R)) (m : ℕ)
abbrev HomFun : _root_.UnitaryShimuraModels.Md.Fn (BaseProd S S') :=
  MultiplierHomFunctor bh (wSys S (prjTwo S S') ob un) (wSys S' (prjTwo' S S') ob un') m
variable {S S' ob bh un un' m}
def CorrespondsToHom {x : Sp T ⟶ BaseProd S S'} (a : (HomFun S S' ob bh un un' m).obj x) {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T}
    (φ : Hom u.X u'.X) : Prop :=
  ∃ g g', NaiveObjectBaseChange (RingHom.id T) u (objOf S (prjTwo S S') x) g ∧ NaiveObjectBaseChange (RingHom.id T) u' (objOf S' (prjTwo' S S') x) g' ∧
    Hom.m (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X) ≫ g' = g ≫ Hom.m φ
theorem rel_ex (s : R →+* T) {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T} (φ : Hom u.X u'.X)
    (hm : Mult (IsogenyCorrespondence.pcl u) (IsogenyCorrespondence.pcl u') φ m) :
    ∃ a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u'), CorrespondsToHom a φ := by
  obtain ⟨g, hg⟩ := exists_baseChange_pointPair_fst (S := S) (S' := S') ob s u u'
  obtain ⟨g', hg'⟩ := exists_baseChange_pointPair_snd (S := S) (S' := S') ob s u u'
  exact ⟨⟨bcHom bh hg.b.bc hg'.b.bc φ, multiplier_baseChange₂ hg.b.bc hg'.b.bc hg.b.li hg'.b.li (baseChangeHom_comm bh _ _ φ) hm⟩,
    g, g', hg, hg', baseChangeHom_comm bh _ _ φ⟩
theorem rel_surj (s : R →+* T) {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T}
    (a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u')) : ∃ φ : Hom u.X u'.X, CorrespondsToHom a φ := by
  obtain ⟨g, hg⟩ := exists_baseChange_pointPair_fst (S := S) (S' := S') ob s u u'
  obtain ⟨g', hg'⟩ := exists_baseChange_pointPair_snd (S := S) (S' := S') ob s u u'
  obtain ⟨φ, e⟩ := transport bh (isUnit_level_of_ringHom un s) (isUnit_level_of_ringHom un' s) hg hg' a.1
  exact ⟨φ, g, g', hg, hg', e⟩
theorem rel_uniq (s : R →+* T) {x : Sp T ⟶ BaseProd S S'} {a b : (HomFun S S' ob bh un un' m).obj x}
    {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T} {φ ψ : Hom u.X u'.X} (ha : CorrespondsToHom a φ) (hb : CorrespondsToHom b ψ) :
    a = b ↔ φ = ψ := by
  obtain ⟨g, g', hg, hg', e⟩ := ha
  obtain ⟨c, c', hc, hc', e'⟩ := hb
  obtain rfl : g = c := hg.b.uniq i.hn (isUnit_level_of_ringHom un s) hc.b
  obtain rfl : g' = c' := hg'.b.uniq i'.hn (isUnit_level_of_ringHom un' s) hc'.b
  have := (isBaseChange_id_iff.1 hg.b.bc).1
  constructor
  · rintro rfl
    exact Hom.ext' ((cancel_epi g).1 (e.symm.trans e'))
  · rintro rfl
    exact Subtype.ext (hom_ext hg'.b.bc (e.trans e'.symm))
theorem rel_P (P : IsogenyCorrespondence.ObjectHomProperty i i' R) (hP : IsogenyCorrespondence.ObjectHomProperty.Closed P) [IsNoetherianRing T] (s : R →+* T) {u : IwahoriModel.SG.NaiveModuliObject i T}
    {u' : IwahoriModel.SG.NaiveModuliObject i' T} {φ : Hom u.X u'.X} {a : (HomFun S S' ob bh un un' m).obj (ptPair S S' s u u')} (h : CorrespondsToHom a φ) :
    P T s u u' φ ↔ P T (strOf S (prjTwo S S') (ptPair S S' s u u')) _ _ (a.1 : Hom (objOf S (prjTwo S S') (ptPair S S' s u u')).X
      (objOf S' (prjTwo' S S') (ptPair S S' s u u')).X) := by
  obtain ⟨g, g', hg, hg', e⟩ := h
  rw [structureHom_pointPair]
  exact trans_P P hP s hg hg' e
theorem map_eq_of_correspondsToHom (s : R →+* T) {σ : T →+* T'} {u : IwahoriModel.SG.NaiveModuliObject i T} {u' : IwahoriModel.SG.NaiveModuliObject i' T} {v : IwahoriModel.SG.NaiveModuliObject i T'}
    {v' : IwahoriModel.SG.NaiveModuliObject i' T'} {g : v.X.A ⟶ u.X.A} {g' : v'.X.A ⟶ u'.X.A} (hg : NaiveObjectBaseChange σ u v g) (hg' : NaiveObjectBaseChange σ u' v' g')
    {φ : Hom u.X u'.X} {φ' : Hom v.X v'.X} (e : Hom.m φ' ≫ g' = g ≫ Hom.m φ) {x : Sp T ⟶ BaseProd S S'}
    {x' : Sp T' ⟶ BaseProd S S'} (h : spm σ ≫ x = x') {a : (HomFun S S' ob bh un un' m).obj x}
    {b : (HomFun S S' ob bh un un' m).obj x'} (ha : CorrespondsToHom a φ) (hb : CorrespondsToHom b φ') :
    (HomFun S S' ob bh un un' m).map σ h a = b := by
  obtain ⟨p, p', hp, hp', ep⟩ := ha
  obtain ⟨q, q', hq, hq', eq⟩ := hb
  have n1 := (hg.comp hq (RingHom.id_comp _))
  have n2 := (hp.comp (baseChange_objOf_comparison ob σ h) (RingHom.comp_id _))
  have n1' := (hg'.comp hq' (RingHom.id_comp _))
  have n2' := (hp'.comp (baseChange_objOf_comparison ob σ h) (RingHom.comp_id _))
  have e1 := n1.b.uniq i.hn (isUnit_level_of_ringHom un (σ.comp s)) n2.b
  have e2 := n1'.b.uniq i'.hn (isUnit_level_of_ringHom un' (σ.comp s)) n2'.b
  refine Subtype.ext (hom_ext n1'.b.bc ?_)
  have h0 := baseChangeHom_comm bh (baseChange_objOf_comparison (S := S) (c := prjTwo S S') ob σ h).b.bc (baseChange_objOf_comparison (S := S') (c := prjTwo' S S') ob σ h).b.bc a.1
  rw [e2]
  show _ ≫ wCmp ob σ h ≫ p' = _
  rw [← Category.assoc]
  erw [h0]
  have l : (wCmp ob σ h ≫ Hom.m (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)) ≫ p' =
      (q ≫ g) ≫ Hom.m φ :=
    (Category.assoc _ _ _).trans ((congrArg (wCmp ob σ h ≫ ·) ep).trans ((Category.assoc _ _ _).symm.trans
      (by rw [e1])))
  refine l.trans ?_
  have r : Hom.m (b.1 : Hom (objOf S (prjTwo S S') x').X (objOf S' (prjTwo' S S') x').X) ≫ q' ≫ g' = (q ≫ g) ≫ Hom.m φ := by
    rw [← Category.assoc, eq]
    exact (Category.assoc _ _ _).trans ((congrArg (q ≫ ·) e).trans (Category.assoc _ _ _).symm)
  rw [← e2]
  exact r.symm
end IwahoriModel.BaseProductRelation
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.AbelianHomFunctor (baseChangeHom_comm hom_ext)
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS _root_.UnitaryShimuraModels.Cl _root_.IwahoriModel.SG.Md _root_.IwahoriModel.GlobalSectionsBound _root_.IwahoriModel.MultiplierGluing _root_.IwahoriModel.HomomorphismTransport _root_.IwahoriModel.BaseProductRelation
theorem multiplierHom_representable_finite : HomRep := by
  intro k _ _ D i i' R _ _ S S' m P hm ht un un' unt hP hM
  have ob : IwahoriModel.SG.ObjectBaseChange₂ := IwahoriModel.SG.objectBaseChange_of_hom_baseChange bcEx_holds bcHom_holds
  have bh : HomBaseChange := bcHom_holds
  obtain ⟨_, _, _, _, hf, hj, hq, e⟩ := S.qp
  obtain ⟨_, _, _, _, hf', hj', hq', e'⟩ := S'.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : LocallyOfFiniteType S'.π := by rw [← e']; infer_instance
  haveI : LocallyOfFiniteType (prjTwo S S' ≫ S.π) := inferInstance
  haveI : LocallyOfFinitePresentation (prjTwo S S' ≫ S.π) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  obtain ⟨Z₀, ζ, hζ, ⟨r⟩⟩ := mult_glue bh (prjTwo S S' ≫ S.π) (wSys S (prjTwo S S') ob un) (wSys S' (prjTwo' S S') ob un') m
  haveI := hζ
  haveI : LocallyOfFiniteType (ζ ≫ prjTwo S S' ≫ S.π) := inferInstance
  haveI : IsLocallyNoetherian Z₀ := LocallyOfFiniteType.isLocallyNoetherian (ζ ≫ prjTwo S S' ≫ S.π)
  let G := HomFun S S' ob bh un un' m
  let Px : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ BaseProd S S'}, G.obj x → Prop := fun {T _ x} a =>
    P T (strOf S (prjTwo S S') x) _ _ (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)
  let Q : ∀ {T : Type} [CommRing T], (Sp T ⟶ Z₀) → Prop := fun {T _} z => Px (r.surj z rfl).choose
  have Q_pt : ∀ {T : Type} [CommRing T] {x : Sp T ⟶ BaseProd S S'} (a : G.obj x), Q (r.pt a) ↔ Px a := by
    intro T _ x a
    have key : ∀ {x₁ : Sp T ⟶ BaseProd S S'} (e : x₁ = x) (a₁ : G.obj x₁), r.pt a₁ = r.pt a → (Px a₁ ↔ Px a) := by
      rintro _ rfl a₁ h; rw [r.inj _ _ h]
    exact key (r.ovr a) _ (r.surj (r.pt a) rfl).choose_spec
  have map_P : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] {x : Sp T ⟶ BaseProd S S'} (a : G.obj x),
      ∃ J : Ideal T, ∀ (A : Type) [CommRing A] (σ : T →+* A) {x' : Sp A ⟶ BaseProd S S'} (h : spm σ ≫ x = x'),
        Px (G.map σ h a) ↔ J ≤ RingHom.ker σ := by
    intro T _ _ x a
    obtain ⟨J, hJ⟩ := hP T (strOf S (prjTwo S S') x) _ _ (a.1 : Hom (objOf S (prjTwo S S') x).X (objOf S' (prjTwo' S S') x).X)
    refine ⟨J, fun A _ σ x' h => ?_⟩
    have := hJ A σ _ _ (wCmp ob σ h) (wCmp ob σ h)
      ((G.map σ h a).1 : Hom (objOf S (prjTwo S S') x').X (objOf S' (prjTwo' S S') x').X)
      (levelBaseChange_of_objBaseChange (baseChange_objOf_comparison ob σ h)) (levelBaseChange_of_objBaseChange (baseChange_objOf_comparison ob σ h)) (baseChangeHom_comm bh _ _ a.1)
    rw [← sOf_comp S (prjTwo S S') σ h] at this
    exact this
  have hQ : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (z : Sp T ⟶ Z₀), ∃ J : Ideal T,
      ∀ (A : Type) [CommRing A] (σ : T →+* A), Q (spm σ ≫ z) ↔ J ≤ RingHom.ker σ := fun z => by
    obtain ⟨a, ha⟩ := r.surj z rfl
    obtain ⟨J, hJ⟩ := map_P a
    refine ⟨J, fun A _ σ => ?_⟩
    have e : r.pt (G.map σ (Category.assoc _ _ _).symm a) = spm σ ≫ z := by rw [r.nat, ha]
    rw [← e, Q_pt]
    exact hJ A σ _
  obtain ⟨H, ι, hι, hcut⟩ := IdealCutOutCondition.cutOut (fun z => Q z) hQ
  have ex : ∀ {T : Type} [CommRing T] [IsNoetherianRing T] (s : R →+* T) {u : IwahoriModel.SG.NaiveModuliObject i T}
      {u' : IwahoriModel.SG.NaiveModuliObject i' T} (φ : Hom u.X u'.X), P T s u u' φ →
      ∃ (a : G.obj (ptPair S S' s u u')) (y : Sp T ⟶ H), y ≫ ι = r.pt a ∧ CorrespondsToHom a φ := by
    intro T _ _ s u u' φ h
    obtain ⟨a, ha⟩ := rel_ex (S := S) (S' := S') (ob := ob) (bh := bh) (un := un) (un' := un') s φ (hM T s u u' φ h)
    obtain ⟨y, hy⟩ := (hcut (r.pt a)).2 ((Q_pt a).2 ((rel_P P hP s ha).1 h))
    exact ⟨a, y, hy, ha⟩
  choose aF yF hy hrel using @ex
  have ov : (ι ≫ ζ ≫ prjTwo' S S') ≫ S'.π = (ι ≫ ζ ≫ prjTwo S S') ≫ S.π := by
    simp only [Category.assoc]; rw [pullback.condition]
  refine ⟨⟨H, ι ≫ ζ ≫ prjTwo S S', ι ≫ ζ ≫ prjTwo' S S', ov, ?_, fun {T _ _} s {u u'} φ h => yF s φ h, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have : pullback.lift (ι ≫ ζ ≫ prjTwo' S S') (ι ≫ ζ ≫ prjTwo S S') ov = ι ≫ ζ := by
      apply pullback.hom_ext
      · exact (pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm
      · exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm
    rw [this]; infer_instance
  · intro T _ _ s u u' φ h
    rw [← Category.assoc, hy, ← Category.assoc, r.ovr, pointPair_comp_fst]
  · intro T _ _ s u u' φ h
    rw [← Category.assoc, hy, ← Category.assoc, r.ovr, pointPair_comp_snd]
  · intro T _ _ s u u' z h₂ h₁
    have e : (z ≫ ι) ≫ ζ = ptPair S S' s u u' := by
      apply pullback.hom_ext
      · rw [pointPair_comp_snd , Category.assoc, Category.assoc]; exact h₁
      · rw [pointPair_comp_fst, Category.assoc, Category.assoc]; exact h₂
    obtain ⟨a, ha⟩ := r.surj (z ≫ ι) e
    have hQa : Px a := (Q_pt a).1 (by rw [ha]; exact (hcut _).1 ⟨z, rfl⟩)
    obtain ⟨φ, hφ⟩ := rel_surj s a
    have hPφ : P T s u u' φ := (rel_P P hP s hφ).2 hQa
    refine ⟨φ, hPφ, (cancel_mono ι).1 ?_⟩
    rw [hy, ← ha, (rel_uniq (un := un) (un' := un') s (hrel s φ hPφ) hφ).2 rfl]
  · intro T _ _ s u u' φ φ' h h' e
    have : r.pt (aF s φ h) = r.pt (aF s φ' h') := by rw [← hy, ← hy, e]
    exact (rel_uniq (un := un) (un' := un') s (hrel s φ h) (hrel s φ' h')).1 (r.inj _ _ this)
  · intro T T' _ _ _ _ s σ u u' v v' φ φ' h h' g g' hg hg' e
    have nb := objBaseChange_of_levelBaseChange hg
    have nb' := objBaseChange_of_levelBaseChange hg'
    have hx : spm σ ≫ ptPair S S' s u u' = ptPair S S' (σ.comp s) v v' := by
      apply pullback.hom_ext
      · rw [Category.assoc, pointPair_comp_snd, pointPair_comp_snd, point_eq_of_objBaseChange ob S' s nb']
      · rw [Category.assoc, pointPair_comp_fst, pointPair_comp_fst, point_eq_of_objBaseChange ob S s nb]
    refine (cancel_mono ι).1 ?_
    rw [hy, Category.assoc, hy, ← r.nat σ hx]
    exact congrArg r.pt (map_eq_of_correspondsToHom s nb nb' e hx (hrel s φ h) (hrel (σ.comp s) φ' h')).symm
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel.IsogenyCorrespondence.Done
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (cloPts infFib lenDim lineCurve secLen trCalc)
open _root_.IwahoriModel.LocDone _root_.IwahoriModel.SG.Done
theorem objAt' : ObjAt := objAt object_baseChange_holds shEx localIsogenyCalculus_holds height rkCalc
theorem cjEx' : HeckeCorrespondenceExists := correspondence_exists_of_inputs localIsogenyCalculus_holds multiplierHom_representable_finite multiplierConditionClosed_holds killsKernelIsClosed_holds objAt' isogMult levelStructureCalculus_holds atwOf qiLoc
theorem cjPts_of (d : IsogenyLatticeDictionary) : HeckeCorrGeometricPoints := heckeCorrGeometricPoints_of_inputs d objAt' relCalc act entry levelStructureCalculus_holds
end IwahoriModel.IsogenyCorrespondence.Done
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
open CategoryTheory Limits AlgebraicGeometry NumberField
noncomputable section
namespace IwahoriModel.IsogenyCorrespondence
open _root_.MiddleDegreeVanishing.HeckeCorrespondence (etCount)
open _root_.UnitaryShimuraModels (SmallScheme₄ Sp spm AbS IsOrderLinearHom HasQuasiInverse)
open _root_.UnitaryShimuraModels.AbS _root_.IwahoriModel.SG
namespace CorrespondenceLegEtale

theorem exists_ring {T R : Type} [CommRing T] [CommRing R] (m : Sp T ⟶ Sp R) : ∃ s : R →+* T, spm s = m :=
  ⟨(Spec.preimage m).hom, Spec.map_preimage m⟩

theorem fin_of_geom {X Y : SmallScheme₄} (d : X ⟶ Y) [IsProper d]
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (y : Sp Ω ⟶ Y), {x : Sp Ω ⟶ X | x ≫ d = y}.Finite) : IsFinite d := by
  suffices LocallyQuasiFinite d from IsFinite.of_isProper_of_locallyQuasiFinite d
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine eq_top_iff.mpr fun x _ => ?_
  obtain ⟨w, hw⟩ := _root_.UnitaryShimuraModels.Hf.ex_geom (d x)
  have hf : (d ⁻¹' {d x}).Finite := by
    convert _root_.UnitaryShimuraModels.ValuativeTestSquares.finite_fibre d w (h _ w) (IsLocalRing.closedPoint _) using 3
    exact (hw _).symm
  exact _root_.UnitaryShimuraModels.ValuativeTestSquares.quasiFiniteAt_of_finite_fibre d x hf

def fibre {Ω : Type} [Field Ω] {C Xe Ce Y : SmallScheme₄} {cc : C ⟶ Y} {g : Xe ⟶ Y} {gC : Ce ⟶ C} {d : Ce ⟶ Xe}
    (pb : IsPullback gC d cc g) (x : Sp Ω ⟶ Xe) :
    {z : Sp Ω ⟶ Ce // z ≫ d = x} ≃ {y : Sp Ω ⟶ C // y ≫ cc = x ≫ g} where
  toFun z := ⟨z.1 ≫ gC, by rw [Category.assoc, pb.w, ← Category.assoc, z.2]⟩
  invFun y := ⟨pb.lift y.1 x y.2, pb.lift_snd _ _ _⟩
  left_inv z := Subtype.ext (pb.hom_ext (pb.lift_fst _ _ _) ((pb.lift_snd _ _ _).trans z.2.symm))
  right_inv y := Subtype.ext (pb.lift_fst _ _ _)

theorem leg_et (c : Cx) {C : SmallScheme₄} (cc : C ⟶ c.S.X) [hp : IsProper cc] (N : ℕ)
    (hN : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s' : c.O₀ →+* Ω) (x : Sp Ω ⟶ c.S.X),
      Function.Injective s' → x ≫ c.S.f = spm s' →
      Finite {y : Sp Ω ⟶ C // y ≫ cc = x} ∧ Nat.card {y : Sp Ω ⟶ C // y ≫ cc = x} = N)
    (hU : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] (s' : c.O₀ →+* T) (I : Ideal T) (y y' : Sp T ⟶ C), I * I = ⊥ →
      IsUnit (c.L.l : T) → (y ≫ cc) ≫ c.S.f = spm s' → y ≫ cc = y' ≫ cc →
      spm (Ideal.Quotient.mk I) ≫ y = spm (Ideal.Quotient.mk I) ≫ y' → y = y')
    {K : Type} [Field K] [CharZero K] (s : c.O₀ →+* K) {Xe Ce : SmallScheme₄} (g : Xe ⟶ c.S.X) (fe : Xe ⟶ Sp K)
    (gC : Ce ⟶ C) (d : Ce ⟶ Xe) (hs : Function.Injective s) (sq : IsPullback g fe c.S.f (spm s))
    (pb : IsPullback gC d cc g) : IsFinite d ∧ Etale d := by
  have hpd : IsProper d := MorphismProperty.of_isPullback pb hp
  have hsm : Smooth fe := MorphismProperty.of_isPullback sq (SmoothOfRelativeDimension.smooth c.dm c.S.f)
  have hl : LocallyOfFiniteType fe := inferInstance
  have : IsLocallyNoetherian Xe := LocallyOfFiniteType.isLocallyNoetherian fe
  have : IsReduced Xe := IwahoriModel.ModuliPoints.FrobeniusClosedPointReduction.red_smooth fe hsm
  have geo : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ Xe),
      Finite {z : Sp Ω ⟶ Ce // z ≫ d = x} ∧ Nat.card {z : Sp Ω ⟶ Ce // z ≫ d = x} = N := fun Ω _ _ x => by
    obtain ⟨t, ht⟩ := exists_ring (x ≫ fe)
    have : CharZero Ω := charZero_of_injective_ringHom t.injective
    have hf : (x ≫ g) ≫ c.S.f = spm (t.comp s) := by
      rw [Category.assoc, sq.w, ← Category.assoc, ← ht, ← AbS.specMap_comp₂₈]
    obtain ⟨a, b⟩ := hN Ω (t.comp s) (x ≫ g) (t.injective.comp hs) hf
    exact ⟨Finite.of_equiv _ (fibre pb x).symm, (Nat.card_congr (fibre pb x)).trans b⟩
  have hfin : IsFinite d := fin_of_geom d fun Ω _ _ y => Set.finite_coe_iff.1 (geo Ω y).1
  refine ⟨hfin, etCount.2 Ce Xe d N (fun T _ _ _ I z z' hI hd hm => ?_) fun Ω _ _ x => (geo Ω x).2⟩
  obtain ⟨t, ht⟩ := exists_ring (z ≫ d ≫ fe)
  have hlu : IsUnit (c.L.l : T) := by
    have h0 : (c.L.l : K) ≠ 0 := Nat.cast_ne_zero.2 c.L.prime.ne_zero
    simpa using h0.isUnit.map t
  have e₁ : ∀ z₀ : Sp T ⟶ Ce, (z₀ ≫ gC) ≫ cc = (z₀ ≫ d) ≫ g := fun z₀ => by
    rw [Category.assoc, pb.w, Category.assoc]
  refine pb.hom_ext (hU T (t.comp s) I _ _ hI hlu ?_ ?_ ?_) hd
  · rw [e₁, Category.assoc, Category.assoc, sq.w, AbS.specMap_comp₂₈, ht]
    simp only [Category.assoc]
  · rw [e₁, e₁, hd]
  · rw [← Category.assoc, hm, Category.assoc]
end CorrespondenceLegEtale

theorem heckeCorrLegsFiniteEtale_of_proper (cp : HeckeCorrGeometricPoints) (pr : HeckeCorrLegsProper) (dc : IsogenyLatticeDictionary) (oa : ObjAt) (kt : LocalIsogenyCalculus) : HeckeCorrLegsFiniteEtale := by
  intro c w j J E _ _ v lw K _ _ s Xe Ce g fe gC d h₁ h₂ hs sq leg
  rcases leg with pb | pb
  · have := (pr c w j J).2
    refine CorrespondenceLegEtale.leg_et c J.c₂ (Nat.card {d : LocalGL₃ v ⧸ KLf v // d.out ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j}) ?_
      (fun T _ _ s' I y y' hI hl hf h hm => HeckeCorrLegLiftUnique.leg_two J oa kt hI hl hf h hm) s g fe gC d hs sq pb
    intro Ω _ _ _ s' x hi hx
    obtain ⟨p, hp⟩ := HeckeCorrLegsFinite.exists_marked_point_of_geometric_point oa hi hx
    obtain ⟨f, hf⟩ := HeckeCorrLegsFinite.card_two J lw dc cp hi h₁ h₂ hp
    have := HeckeCorrLegsFinite.fin_two v j
    exact ⟨Finite.of_surjective f hf.2, (Nat.card_congr (Equiv.ofBijective f hf)).symm⟩
  · have := (pr c w j J).1
    refine CorrespondenceLegEtale.leg_et c J.c₁ (Nat.card {d : LocalGL₃ v ⧸ KLf v // d.out⁻¹ ∈ UnitarySimilitudeShimura.HeckeDoubleCoset₂ v (2 * Rank.r) j}) ?_
      (fun T _ _ s' I y y' hI hl hf h hm => HeckeCorrLegLiftUnique.leg_one J oa kt hI hl hf h hm) s g fe gC d hs sq pb
    intro Ω _ _ _ s' x hi hx
    obtain ⟨p, hp⟩ := HeckeCorrLegsFinite.exists_marked_point_of_geometric_point oa hi hx
    obtain ⟨f, hf⟩ := HeckeCorrLegsFinite.card_one J lw dc cp hi h₁ h₂ hp hx
    have := HeckeCorrLegsFinite.fin_one v h₂
    exact ⟨Finite.of_surjective f hf.2, (Nat.card_congr (Equiv.ofBijective f hf)).symm⟩
end IwahoriModel.IsogenyCorrespondence
end
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace IwahoriModel.IsogenyCorrespondence.Done
open _root_.IwahoriModel.LocDone _root_.IwahoriModel.SG.Done
theorem cjPts' : HeckeCorrGeometricPoints := cjPts_of dict
theorem cjProp' : HeckeCorrLegsProper := heckeCorrLegsProper_of_goodIso (IwahoriModel.SG.good_reduction_of_isogenous IwahoriModel.SG.object_extension_holds) objAt'
theorem cjEt' : HeckeCorrLegsFiniteEtale := heckeCorrLegsFiniteEtale_of_proper cjPts' cjProp' dict objAt' localIsogenyCalculus_holds
theorem cjFour' : HeckeCorrTopLegsIso := heckeCorrTopLegsIso_of_height cjPts' cjProp' objAt' localIsogenyCalculus_holds height
theorem corrOf' : HeckeCorrIntegralPoints := heckeCorrIntegralPoints_of_proper_of_finiteEtale cjProp' cjEt'
theorem rlEx' : ReductionSystemExists := reductionSystemExists_of_heckeCorr objAt' act entry relCalc levelStructureCalculus_holds specializationMapSurjective_holds₃ isogenyReductionCommonRing_holds isogenyReductionAlgebraicModels_holds dict latticesOfHeckeType_holds cjEx' cjPts' corrOf'
theorem ordAll' (h₁ : CMPointExistence) (h₂ : Orb) (h₃ : LocEnd) (h₄ : UniformisedCompactification.Cmp) (h₅ : AlgebraicValuationRingsAbovePrime) : OrdAll :=
  ordAll_of h₁ h₂ h₃ cmOrb cmDown cmSpread (cmOrd ordinaryCMPoints_holds polOf) (EtaleDuality.clopen 2 Nat.prime_two) h₄ h₅
end IwahoriModel.IsogenyCorrespondence.Done
end
section
set_option linter.unusedSectionVars false
open IwahoriModel (Rank)
variable [Rank]
namespace UnitaryVanishing
open IwahoriModel.LocDone IwahoriModel.SG.Done IwahoriModel.IsogenyCorrespondence IwahoriModel.IsogenyCorrespondence.Done
theorem rkAll : ModuliProblemHypotheses :=
  have os := ordSymC rlEx' reductionSystemSubspaces_holds nilCalc objAt' levelStructureCalculus_holds
  have se := strEq objAt' localIsogenyCalculus_holds rkCalc nilCalc MiddleDegreeVanishing.HeckeCorrespondence.cloPts os
  ⟨localIsogenyCalculus_holds, height, rkCalc, nilCalc, factP, reductionSystemSubspaces_holds, latticesOfHeckeType_holds, ordinaryCMPoints_holds, polOf, isogenyAttachedCharZero_holds, typeIsogenyFromLattice_holds, specializationMapSurjective_holds₃, isogenyReductionCommonRing_holds, isogenyReductionAlgebraicModels_holds, relCalc, act, entry,
    levelStructureCalculus_holds, objAt', killsKernelIsClosed_holds, isogMult, dict, cjEx', cjProp', cjEt', cjFour', cjPts', corrOf', atwOf,
    strMem objAt' MiddleDegreeVanishing.HeckeCorrespondence.cloPts se nilCalc os, se⟩
end UnitaryVanishing
end
