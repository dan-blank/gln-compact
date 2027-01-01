import Functoriality.SmallRank.HeckeAlgebras.DegreeShifting.Statements
import Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.IwahoriCharacter
import Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.NonSplitPlaces
section
open NumberField
open scoped Classical
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeShiftingLevels
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem det_one {w : Pl F} {g : TameTaylorWilesSystems.Gv w 2} (h : g ∈ TameTaylorWilesSystems.Kx w 2) : Valued.v g.val.det = 1 :=
  ((DerivedPatching.UOperatorInvertibility.mem_maximal_compact_iff g).1 h).2
def detOneModLevel (w : Pl F) : Subgroup (TameTaylorWilesSystems.Gv w 2) where
  carrier := {g | g ∈ TameTaylorWilesSystems.Kx w 2 ∧ Valued.v (g.val.det - 1) < 1}
  one_mem' := ⟨one_mem _, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    have e : (a * b).val.det - 1 = (a.val.det - 1) * b.val.det + (b.val.det - 1) := by
      rw [Units.val_mul, Matrix.det_mul]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ hb'
    rw [map_mul, det_one hb, mul_one]; exact ha'
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, ?_⟩
    have e0 : (a⁻¹).val.det * a.val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp
    have e : (a⁻¹).val.det - 1 = -((a.val.det - 1) * (a⁻¹).val.det) := by
      linear_combination e0
    rw [e, Valuation.map_neg, map_mul, det_one (inv_mem ha), mul_one]; exact ha'
theorem detOneModLevel_det (w : Pl F) : IsDet1 w (detOneModLevel w) := fun _ => Iff.rfl
theorem detOneModLevel_le (w : Pl F) : detOneModLevel w ≤ TameTaylorWilesSystems.Kx w 2 := fun _ h => h.1
theorem detOneModLevel_open (w : Pl F) : IsOpen (detOneModLevel w : Set (TameTaylorWilesSystems.Gv w 2)) := by
  have e : (detOneModLevel w : Set (TameTaylorWilesSystems.Gv w 2)) = (TameTaylorWilesSystems.Kx w 2 : Set (TameTaylorWilesSystems.Gv w 2)) ∩
      (fun g : TameTaylorWilesSystems.Gv w 2 => g.val.det - 1) ⁻¹' {x | Valued.v x < 1} := rfl
  rw [e]
  have e1 : {x : Fv w | Valued.v x < 1} = {x : Fv w | (Valued.v : Valuation (Fv w) _).restrict x < 1} :=
    Set.ext fun x => by simp
  rw [e1]
  refine (TameTaylorWilesSystems.A2.par_open (v := w) _).inter (IsOpen.preimage ?_ (Valued.isOpen_ball _ 1))
  exact (Units.continuous_val.matrix_det).sub continuous_const
theorem detOneModLevel_normal (w : Pl F) : ((detOneModLevel w).subgroupOf (TameTaylorWilesSystems.Kx w 2)).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hn ⊢
  refine ⟨(g * n * g⁻¹).2, ?_⟩
  have e : ((g * n * g⁻¹ : TameTaylorWilesSystems.Kx w 2) : TameTaylorWilesSystems.Gv w 2).val.det = (n : TameTaylorWilesSystems.Gv w 2).val.det := by
    have e0 : (g.1⁻¹).val.det * g.1.val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp
    show ((g.1 * n.1 * g.1⁻¹)).val.det = _
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul]
    linear_combination n.1.val.det * e0
  rw [e]; exact hn.2
theorem iwahori_le_maximalCompact₆ (w : Pl F) : TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ≤ TameTaylorWilesSystems.Kx w 2 := by
  rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact LocallySymmetricDeRham.HeckeIwahoriComparison.iwahori_le_integralGL₁₃ w
theorem not_dvd_relIndex_iwahori₂ {l : ℕ} (hl : l.Prime) {w : Pl F} (hd : DegOne l w) : ¬ l ∣ (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2).relIndex (TameTaylorWilesSystems.Kx w 2) := by
  obtain ⟨-, h1, h2⟩ := hd
  have h0 : (l : Fv w) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact WithZero.zero_ne_coe h2
  have hp : TameTaylorWilesSystems.Unif (Units.mk0 (l : Fv w) h0) := h2
  have hc := DerivedPatching.UOperatorInvertibility.card_iwahori_double_coset_eq_absNorm hp
  have hq : Ideal.absNorm w.asIdeal = l := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact h1
  rw [hq] at hc
  have : Finite (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ⧸ DerivedPatching.UOperatorInvertibility.ConjugateIntersectionSubgroup₂ (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) DerivedPatching.UOperatorInvertibility.swapMatrix₄ (DerivedPatching.UOperatorInvertibility.om (Units.mk0 (l : Fv w) h0))) :=
    Nat.finite_of_card_ne_zero (by rw [hc]; exact hl.ne_zero)
  have e : (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2).relIndex (TameTaylorWilesSystems.Kx w 2) = l + 1 := by
    have := Nat.card_congr (Equiv.ofBijective _ (DerivedPatching.UOperatorInvertibility.bm_bijective (DerivedPatching.UOperatorInvertibility.bn hp)))
    rw [Finite.card_option, hc] at this
    exact this.symm
  rw [e]
  intro h
  exact hl.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl l)).1 h))
end ArithmeticGroupCohomology.DegreeShiftingLevels
end
end
section
open NumberField
open scoped Classical
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeShiftingLevels
variable {F : CharactersWithLocalConditions.Fld} [NumberField F]
theorem localLevel_eq_maximalCompact_of_notMem {Y : Finset (Pl F)} {w : Pl F} (h : w ∉ Y) : DerivedPatching.IwahoriLevelOn Y w = TameTaylorWilesSystems.Kx w 2 := if_neg h
theorem maximalCompact_le_integralGL₂ (w : Pl F) : TameTaylorWilesSystems.Kx w 2 ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := (TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃ (v := w) (a := 2)).le
theorem levels (hFS : FintzenShinPairExists₂) (l m : ℕ) (hl : l.Prime) (hm : 0 < m) (S X Y : Finset (Pl F)) (I : Set (Pl F))
    (hS : ∀ w ∈ S, DegOne l w) (hSX : ∀ w ∈ S, w ∉ X) (hSY : ∀ w ∈ S, w ∉ Y) (hXY : ∀ w ∈ X, w ∉ Y)
    (hSI : ∀ w ∈ I, w ∉ S) :
    ∃ J J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2), (∀ w ∈ S, IsIwahoriCongruenceSubgroup w m (J w)) ∧ (∀ w ∈ X, IsDet1 w (J w)) ∧
      (∀ w, w ∉ S → w ∉ X → J w = DerivedPatching.IwahoriLevelOn Y w) ∧ IsLev J ∧ Small Y I J ∧ Small Y I J₁ ∧ (∀ w ∈ I, J₁ w = DerivedPatching.IwahoriLevelOn Y w) ∧
      ∀ w, J w ≤ J₁ w ∧ ((J w).subgroupOf (J₁ w)).Normal ∧ ¬ l ∣ (J₁ w).relIndex (DerivedPatching.IwahoriLevelOn Y w) := by
  have ch : ∀ w : Pl F, ∃ K : Subgroup (TameTaylorWilesSystems.Gv w 2), w ∈ S → IsIwahoriCongruenceSubgroup w m K ∧ IsOpen (K : Set (TameTaylorWilesSystems.Gv w 2)) ∧
      K ≤ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 ∧ (K.subgroupOf (TameTaylorWilesSystems.IwahoriSubgroup₃ w 2)).Normal := fun w => by
    by_cases h : w ∈ S
    · obtain ⟨K, hK⟩ := (hFS F w l m hl hm (hS w h)).2
      exact ⟨K, fun _ => hK⟩
    · exact ⟨⊥, fun h' => absurd h' h⟩
  choose Jm hJm using ch
  let J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2) := fun w => if w ∈ S then Jm w else if w ∈ X then detOneModLevel w else DerivedPatching.IwahoriLevelOn Y w
  let J₁ : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2) := fun w => if w ∈ S then TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 else DerivedPatching.IwahoriLevelOn Y w
  have eS : ∀ w ∈ S, J w = Jm w := fun w h => if_pos h
  have eX : ∀ w, w ∉ S → w ∈ X → J w = detOneModLevel w := fun w h h' => (if_neg h).trans (if_pos h')
  have eO : ∀ w, w ∉ S → w ∉ X → J w = DerivedPatching.IwahoriLevelOn Y w := fun w h h' => (if_neg h).trans (if_neg h')
  have fS : ∀ w ∈ S, J₁ w = TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 := fun w h => if_pos h
  have fO : ∀ w, w ∉ S → J₁ w = DerivedPatching.IwahoriLevelOn Y w := fun w h => if_neg h
  have lJw := LocallySymmetricDeRham.HeckeIwahoriComparison.lev_J Y
  have hopen : ∀ w, IsOpen (J w : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => by
    by_cases h : w ∈ S
    · rw [eS w h]
      exact ⟨(hJm w h).2.1, ((hJm w h).2.2.1.trans (iwahori_le_maximalCompact₆ w)).trans (maximalCompact_le_integralGL₂ w)⟩
    · by_cases h' : w ∈ X
      · rw [eX w h h']; exact ⟨detOneModLevel_open w, (detOneModLevel_le w).trans (maximalCompact_le_integralGL₂ w)⟩
      · rw [eO w h h']; exact lJw.1 w
  have hfin : Set.Finite {w | J w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)} :=
    (lJw.2.union ((S.finite_toSet).union X.finite_toSet)).subset fun w hw => by
      by_contra hn
      simp only [Set.mem_union, not_or, Finset.mem_coe] at hn
      exact hw ((eO w hn.2.1 hn.2.2).trans (by_contra hn.1))
  have hopen₁ : ∀ w, IsOpen (J₁ w : Set (TameTaylorWilesSystems.Gv w 2)) ∧ J₁ w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := fun w => by
    by_cases h : w ∈ S
    · rw [fS w h]; exact ⟨TameTaylorWilesSystems.A2.par_open _, (iwahori_le_maximalCompact₆ w).trans (maximalCompact_le_integralGL₂ w)⟩
    · rw [fO w h]; exact lJw.1 w
  have hfin₁ : Set.Finite {w | J₁ w ≠ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)} :=
    (lJw.2.union S.finite_toSet).subset fun w hw => by
      by_contra hn
      simp only [Set.mem_union, not_or, Finset.mem_coe] at hn
      exact hw ((fO w hn.2).trans (by_contra hn.1))
  have hY : ∀ w ∈ Y, w ∉ S ∧ w ∉ X := fun w h => ⟨fun h' => hSY w h' h, fun h' => hXY w h' h⟩
  have hle : ∀ w, J w ≤ J₁ w := fun w => by
    by_cases h : w ∈ S
    · rw [eS w h, fS w h]; exact (hJm w h).2.2.1
    · rw [fO w h]
      by_cases h' : w ∈ X
      · rw [eX w h h', localLevel_eq_maximalCompact_of_notMem (hXY w h')]; exact detOneModLevel_le w
      · rw [eO w h h']
  have hle₁ : ∀ w, J₁ w ≤ DerivedPatching.IwahoriLevelOn Y w := fun w => by
    by_cases h : w ∈ S
    · rw [fS w h, localLevel_eq_maximalCompact_of_notMem (hSY w h)]; exact iwahori_le_maximalCompact₆ w
    · rw [fO w h]
  refine ⟨J, J₁, fun w h => ?_, fun w h => ?_, eO, ⟨hopen, hfin⟩, ⟨⟨hopen, hfin⟩, fun w => (hle w).trans (hle₁ w),
    fun w h => eO w (hY w h).1 (hY w h).2, fun w h => ?_⟩, ⟨⟨hopen₁, hfin₁⟩, hle₁, fun w h => fO w (hY w h).1,
    fun w h => Or.inl (fO w (hSI w h))⟩, fun w h => fO w (hSI w h), fun w => ⟨hle w, ?_, ?_⟩⟩
  · rw [eS w h]; exact (hJm w h).1
  · have hs : w ∉ S := fun h' => hSX w h' h
    rw [eX w hs h]; exact detOneModLevel_det w
  · have hs := hSI w h
    by_cases h' : w ∈ X
    · refine Or.inr ⟨hXY w h', ?_⟩
      rw [eX w hs h']; exact detOneModLevel_det w
    · exact Or.inl (eO w hs h')
  · by_cases h : w ∈ S
    · rw [eS w h, fS w h]; exact (hJm w h).2.2.2
    · rw [fO w h]
      by_cases h' : w ∈ X
      · rw [eX w h h', localLevel_eq_maximalCompact_of_notMem (hXY w h')]; exact detOneModLevel_normal w
      · rw [eO w h h', Subgroup.subgroupOf_self]; infer_instance
  · by_cases h : w ∈ S
    · rw [fS w h, localLevel_eq_maximalCompact_of_notMem (hSY w h)]; exact not_dvd_relIndex_iwahori₂ hl (hS w h)
    · rw [fO w h, Subgroup.relIndex_self]
      exact fun hh => hl.one_lt.ne' (Nat.dvd_one.1 hh)
end ArithmeticGroupCohomology.DegreeShiftingLevels
end
end
section
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
open UnitaryLift (cP)
open TameTaylorWilesSystems (Pl Fv)
noncomputable section
namespace ArithmeticGroupCohomology.DegreeShiftingLevels
variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F] {E E' : Cf l} {q N m : ℕ}
theorem coh_triv {S T 𝒢 Γ A : Type} [CommRing S] [CommRing T] [Algebra S T] [Group 𝒢] [Group Γ] [AddCommGroup A] [Module S A]
    {L : Level S 𝒢} (a : L.Act T) (ι : Γ →* 𝒢) (j : ℕ) [Subsingleton A] : Subsingleton (coh a A ι j) := by
  have : Subsingleton (Fn a A) := ⟨fun x y => Fn.ext fun g => Subsingleton.elim _ _⟩
  have h0 : CategoryTheory.CategoryStruct.id (coef a A ι) = 0 := by
    ext x
    exact Subsingleton.elim (α := Fn a A) _ _
  have hz : CategoryTheory.Limits.IsZero ((groupCohomology.functor T Γ j).obj (coef a A ι)) :=
    CategoryTheory.Functor.map_isZero _ ((CategoryTheory.Limits.IsZero.iff_id_eq_zero _).2 h0)
  exact ModuleCat.subsingleton_of_isZero hz
theorem ann_top {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ}
    (a : LocalGlobalTorsion.opI Yu B → OE E) (Z : DerivedPatching.PGL2IwahoriSystem (PolarisedDeformation.DiamondGroupRing E q N) Y c (LocalGlobalTorsion.opI Yu B) ϖ) :
    LocalGlobalTorsion.primaryCohomologyAnnihilator Z (DerivedPatching.residualSystemMaximalIdeal (PolarisedDeformation.aug E q N : PolarisedDeformation.DiamondGroupRing E q N →+* OE E) a) (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ 0) = ⊤ := by
  have : Subsingleton (PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ 0) :=
    Ideal.Quotient.subsingleton_iff.2 (by rw [pow_zero, Ideal.one_eq_top])
  refine (Ideal.eq_top_iff_one _).2 (Ideal.mem_iInf.2 fun j => Ideal.mem_comap.2 (Module.mem_annihilator.2 fun x => ?_))
  have := coh_triv (A := PolarisedDeformation.DiamondGroupRing E q N ⧸ DerivedPatching.maximalIdealExtension₂ E (PolarisedDeformation.DiamondGroupRing E q N) ^ 0) Z.a (rationalToAdelicPGL F) j
  exact Subsingleton.elim (α := DerivedPatching.PrimaryPart _ _) _ _
theorem tm_of_hkOf_ok {Y Yu B : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → PolarisedDeformation.DiamondGroupRing E q N} {ϖ} {u : Pl F → OE E}
    (h : (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).Ok) : DerivedPatching.Tm Y c ϖ := by
  refine ⟨fun w hw => ?_, h.unif⟩
  have h1 := h.tame w 0
  have e : (LocalGlobalTorsion.heckeDataOfPGL2System _ (PolarisedDeformation.aug E q N) Y Yu B c ϖ u).d w 0 = c w := by
    show (if w ∈ Y then ![c w, fun y => c w y⁻¹] else 1 : Fin 2 → Fv w → PolarisedDeformation.DiamondGroupRing E q N) 0 = _
    rw [if_pos hw]; rfl
  rw [e] at h1
  exact h1
theorem tm_map_ringHom {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {Y : Finset (Pl F)} {c : ∀ w : Pl F, Fv w → S} {ϖ}
    (h : DerivedPatching.Tm Y c ϖ) : DerivedPatching.Tm Y (fun w y => f (c w y)) ϖ := by
  refine ⟨fun w hw => ?_, h.2⟩
  obtain ⟨h1, h2, h3⟩ := h.1 w hw
  exact ⟨by simp only [h1, map_one], fun x y hx hy => by simp only [h2 x y hx hy, map_mul],
    fun x hx => by simp only [h3 x hx, map_one]⟩
theorem prodSubgroupPGL_mono {J J' : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : ∀ w, J w ≤ J' w) : prodSubgroupPGL J ≤ prodSubgroupPGL J' :=
  Subgroup.map_mono (iInf_mono fun w => Subgroup.comap_mono (h w))
theorem lev_of {J : ∀ w : Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} (h : IsLev J) {K : Subgroup (PGa F)} (hK : K = prodSubgroupPGL J) : IsLevelPGL K := by
  subst hK
  exact ⟨prodSubgroupPGL_mono fun w => (h.1 w).2, J, h, le_rfl⟩
end ArithmeticGroupCohomology.DegreeShiftingLevels
end
end
