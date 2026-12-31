import Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.Defs
import Functoriality.SmallRank.GaloisRepresentations.GlobalLifts.SL2Perfect
import Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Functoriality.SmallRank.GaloisRepresentations.Adequacy.DihedralCase
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Functoriality.SmallRank.Algebra.PatchingAlgebra.IrreducibleProducts
import Functoriality.SmallRank.Algebra.PatchingAlgebra.FullSupport
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open PolarisedDeformation (Big)
open EllipticTateModule (IsOpenKernelHom ez um)
open EllipticTateModule.BigImagePersistence
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect
variable {l : ℕ} [Fact l.Prime]

lemma eb_eq_modCyclotomicCharacter (g : G) : eb l g = (modCyclotomicCharacter l g : ZMod l) := rfl

lemma mem_gal_cyclotomic_of_modCyclotomic_eq_one {g : G} (h : eb l g = 1) : g ∈ Gal (cyc l) := mem_cyc.2 (Units.ext h)

lemma eb_eq_one_of_mem_Gal_cyc {g : G} (h : g ∈ Gal (cyc l)) : eb l g = 1 := by rw [eb_eq_modCyclotomicCharacter, mem_cyc.1 h]; rfl

theorem sl_in {F L : Fld} {r : Rep 2 (ZMod l)} (hl : 5 ≤ l) (hFL : F ≤ L) (un : UnramIn l L) (res : IsBigResidualCyclotomicDet F r) :
    (∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → ∃ g ∈ Gal L ⊓ Gal (cyc l), r g = s) := by
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti hFL hg
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  have odd : l ≠ 2 := by omega
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by rw [ZMod.ringChar_zmod_n]; exact odd)
  have a0 : a ≠ 0 := fun h => ha (h ▸ IsSquare.zero)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 a a0)
  obtain ⟨g, gI, gu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
  have gL : g ∈ Gal L := un P hP lP gI
  have gd : (r g).val.det = a := by
    rw [res.det g (hL gL)]; show ((um l (ez l g) : (ZMod l)ˣ) : ZMod l) = a; rw [gu, hu]; rfl
  have sp : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Ine P ≤ Gal F :=
    fun P hP hl g hg => hL (un P hP hl hg)
  have sl : ∀ s : GL (Fin 2) (ZMod l), s.val.det = 1 → s ∈ InertiaImageClosure l r :=
    d2 hl (fun s hs h hh => by
      obtain ⟨t, ht, rfl⟩ := res.full s hs
      exact Hi_conj hm sp ht hh) (h := r g) (Subgroup.subset_closure ⟨P, g, hP, lP, gI, rfl⟩) fun c hc => ha ⟨c, by
        rw [← gd, hc, Matrix.det_smul]; simp [pow_two]⟩
  intro s hs
  obtain ⟨g, gL, rfl⟩ := Hi_lift hmL (fun P hP hl => un P hP hl) (sl s hs)
  exact ⟨g, ⟨gL, mem_gal_cyclotomic_of_modCyclotomic_eq_one (by rw [← res.det g (hL gL)]; exact hs)⟩, rfl⟩

theorem inertia_preserves_SL2 : UnramifiedExtensionKeepsSLTwo := by
  intro l _ F L r hl fd gal un res
  have hL : ∀ {g}, g ∈ Gal L → g ∈ Gal F := fun hg => Gal_anti gal.1 hg
  have sl := sl_in hl gal.1 un res
  have hm := res.fz.1
  have hmL : IsHom (Gal L) r := fun a ha b hb => hm a (hL ha) b (hL hb)
  obtain ⟨N, fN, hN⟩ := res.fz.2
  refine ⟨⟨⟨hmL, N, fN, fun g hg => hN g ⟨hL hg.1, hg.2⟩⟩, fun g hg => res.det g (hL hg), fun s hs => ?_⟩, sl, ?_⟩
  · obtain ⟨g, hg, e⟩ := sl s hs; exact ⟨g, hg.1, e⟩
  obtain ⟨P, hP, lP⟩ := exists_over (Fact.out : l.Prime)
  obtain ⟨v, hv⟩ := unitsToZMod_surjective (-1 : (ZMod l)ˣ)
  obtain ⟨i, iI, iv⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP v
  have iL : i ∈ Gal L := un P hP lP iI
  have ie : eb l i = -1 := by
    show ((um l (ez l i) : (ZMod l)ˣ) : ZMod l) = -1; rw [iv, hv]; rfl
  have hs : (sw l * (r i)⁻¹).val.det = 1 := by
    have h1 : (r i).val.det * ((r i)⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul]; simp
    rw [res.det i (hL iL), ie] at h1
    rw [Units.val_mul, Matrix.det_mul]
    have h2 : (sw l).val.det = -1 := by simp [sw, Matrix.det_fin_two]
    rw [h2]
    simpa using h1
  obtain ⟨t, ⟨tL, tc⟩, ht⟩ := sl _ hs
  refine ⟨t * i, mul_mem tL iL, ?_, ?_⟩
  · rw [eb_eq_modCyclotomicCharacter, map_mul, mem_cyc.1 tc, one_mul, ← eb_eq_modCyclotomicCharacter, ie]
  · rw [hmL _ tL _ iL, ht]
    simp [sw, Matrix.trace_fin_two]

def fd (i : ZMod l →+* kl l) : GL (Fin 2) (ZMod l) →* GL (Fin 2) (kl l) :=
  (Matrix.GeneralLinearGroup.map i).comp dl

lemma dual_dual₂ {A : Type} [CommRing A] (g : GL (Fin 2) A) : dl (dl g) = g := by
  apply Units.ext
  show (((dl g)⁻¹).val)ᵀ = g.val
  rw [← map_inv]
  show (((g⁻¹)⁻¹).val)ᵀᵀ = g.val
  simp

lemma det_dual_eq_one {A : Type} [CommRing A] {g : GL (Fin 2) A} (h : g.val.det = 1) : (dl g).val.det = 1 := by
  have h1 : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul]; simp
  show (((g⁻¹).val)ᵀ).det = 1
  rw [Matrix.det_transpose]
  rwa [h, one_mul] at h1

theorem adequate_conj_SL2 : AdequacyOfBigResidualImage := by
  refine ⟨5, fun l _ L R r hl res ⟨i, X, hX⟩ => ?_⟩
  have hr : ∀ g ∈ Gal L, red R g = X * fd i (r g) * X⁻¹ := fun g hg => Units.ext (hX g hg)
  have key : red R '' (Gal L ⊓ Gal (cyc l) : Subgroup G) = (fun g => X * g * X⁻¹) ''
      (ResidualImage.H0 false 2 (iterateFrobenius (kl l) l 1) : Set (GL (Fin 2) (kl l))) := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨g, hg, rfl⟩
      refine ⟨fd i (r g), ResidualImage.mem_specialLinear_iff.2 ⟨?_, fun a b => ResidualImage.mem_frobeniusFixedSubfield₂.2 ?_⟩, (hr g hg.1).symm⟩
      · have : ((fd i (r g)).val).det = i (dl (r g)).val.det := by
          rw [RingHom.map_det]; rfl
        rw [this, det_dual_eq_one, map_one]
        rw [res.det g hg.1]; exact eb_eq_one_of_mem_Gal_cyc hg.2
      · show i _ ^ l ^ 1 = i _
        rw [pow_one, ← map_pow, ZMod.pow_card]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨d, e⟩ := ResidualImage.mem_specialLinear_iff.1 hy
      choose n hn using fun a b => EllipticTateModule.InertiaUnipotent.fq (e a b)
      let s : Matrix (Fin 2) (Fin 2) (ZMod l) := Matrix.of fun a b => n a b
      have hs : i.mapMatrix s = y.val := by ext a b; simp [s, hn]
      have ds : s.det = 1 := i.injective (by rw [RingHom.map_det, hs, d, map_one])
      let u := Matrix.GeneralLinearGroup.mkOfDetNeZero s (ds ▸ one_ne_zero)
      obtain ⟨g, hg, e⟩ := res.full (dl u) (det_dual_eq_one ds)
      have gc : g ∈ Gal (cyc l) := mem_gal_cyclotomic_of_modCyclotomic_eq_one (by rw [← res.det g hg, e]; exact det_dual_eq_one ds)
      refine ⟨g, ⟨hg, gc⟩, ?_⟩
      have : fd i (dl u) = y := Units.ext (by
        show (Matrix.GeneralLinearGroup.map i (dl (dl u))).val = y.val
        rw [dual_dual₂]; exact hs)
      rw [hr g hg, e, this]
  have ad : Adequate (red R '' (Gal L ⊓ Gal (cyc l) : Subgroup G)) :=
    key ▸ TameTaylorWilesSystems.Ad.adequate_conj _ X (GaloisComparison.adequate_of _ (EllipticTateModule.InertiaUnipotent.sl2 (k := kl l) hl).1)
  have hom : IsHom (Gal L ⊓ Gal (cyc l)) (red R) := fun a ha b hb => by
    rw [hr _ (mul_mem ha.1 hb.1), hr a ha.1, hr b hb.1, res.fz.1 a ha.1 b hb.1, map_mul]; group
  have ir := AutomorphicRepresentationsGL.irr_of_adequate hom ad
  exact ⟨⟨ir, ad, fun h => by omega⟩, fun V hV => ir V fun h hh => hV h hh.1⟩
end TotallyRealModularity.SLTwoPerfect
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsComplexConjugation₄)
noncomputable section
namespace TotallyRealModularity.SLTwoPerfect
section grp
variable {K : Type} [Group K]

lemma der_le (N : Subgroup K) [N.Normal] [h : Group.IsSolvable (K ⧸ N)] : ∃ n, derivedSeries K n ≤ N := by
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).1 h
  refine ⟨n, fun x hx => ?_⟩
  have : (QuotientGroup.mk' N) x ∈ derivedSeries (K ⧸ N) n := by
    rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N)]
    exact ⟨x, hx, rfl⟩
  rw [hn, Subgroup.mem_bot] at this
  exact (QuotientGroup.eq_one_iff x).1 this

lemma sol_of (N : Subgroup K) [N.Normal] {n : ℕ} (h : derivedSeries K n ≤ N) : Group.IsSolvable (K ⧸ N) := by
  refine (Group.isSolvable_def _).2 ⟨n, ?_⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective N), Subgroup.map_eq_bot_iff]
  rwa [QuotientGroup.ker_mk']

lemma der_anti {m n : ℕ} (h : m ≤ n) : derivedSeries K n ≤ derivedSeries K m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine le_trans ?_ ih
    rw [derivedSeries_succ]
    exact Subgroup.commutator_le_left _ _

lemma comm_self (H : Subgroup K) : ⁅H, H⁆ ≤ H :=
  Subgroup.commutator_le.2 fun a ha b hb => by
    rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)

def dS (H : Subgroup K) : ℕ → Subgroup K
  | 0 => H
  | n + 1 => ⁅dS H n, dS H n⁆

lemma derivedSeries_le (H : Subgroup K) (n : ℕ) : dS H n ≤ H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (comm_self _).trans ih

lemma dS_le_derivedSeries (H : Subgroup K) (n : ℕ) : dS H n ≤ derivedSeries K n := by
  induction n with
  | zero => exact le_top
  | succ n ih => exact Subgroup.commutator_mono ih ih

lemma le_map_derivedSeries_of_perfect {A : Type} [Group A] (f : K →* A) (H : Subgroup K) (S : Subgroup A) (p : S ≤ ⁅S, S⁆) (h : S ≤ H.map f)
    (n : ℕ) : S ≤ (dS H n).map f := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine p.trans ?_
    show _ ≤ Subgroup.map f ⁅dS H n, dS H n⁆
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono ih ih
end grp

lemma fix {L : Fld} [FiniteDimensional ℚ L] (H : Subgroup G) (h : Gal L ≤ H) :
    ∃ E : Fld, FiniteDimensional ℚ E ∧ Gal E = H := by
  have o : IsOpen (H : Set G) := Subgroup.isOpen_mono h (isOpen_Gal L)
  have e : Gal (IntermediateField.fixedField H) = H :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨H, Subgroup.isClosed_of_isOpen _ o⟩ : ClosedSubgroup G)
  exact ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 (by change IsOpen (Gal _ : Set G); rwa [e]), e⟩

lemma gal_le {E K : Fld} (h : Gal K ≤ Gal E) : E ≤ K := fun x hx => by
  rw [← InfiniteGalois.fixedField_fixingSubgroup K]
  rintro ⟨g, hg⟩
  exact mem_Gal.1 (h hg) x hx

lemma cc_mem {K : Fld} (hK : TR K) {c : G} (h : IsComplexConjugation₄ c) : c ∈ Gal K := by
  obtain ⟨φ, hφ⟩ := h
  refine mem_Gal.2 fun x hx => φ.injective ?_
  have := hK.2
  have := hK.1
  have := nf K
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp K.val.toRingHom)) ⟨x, hx⟩

lemma tr_of {B : Fld} (fB : FiniteDimensional ℚ B) (h : ∀ c, IsComplexConjugation₄ c → c ∈ Gal B) : TR B := by
  have := nf B
  refine ⟨fB, ⟨fun v => ?_⟩⟩
  obtain ⟨φ, hφ⟩ := exists_ext B v.embedding
  obtain ⟨c, hc⟩ := exists_conj φ
  have m := h c ⟨φ, hc⟩
  rw [NumberField.InfinitePlace.isReal_iff, NumberField.ComplexEmbedding.isReal_iff]
  ext x
  have := hc (x : Qb)
  rw [mem_Gal.1 m _ x.2, hφ] at this
  exact this.symm

variable {l : ℕ} [Fact l.Prime]

def GaloisSubgroupProduct (F L X : Fld) (gL : GalOver F L) (gX : GalOver F X) : Subgroup G where
  carrier := {x | x ∈ Gal F ∧ ∃ h ∈ Gal L, h⁻¹ * x ∈ Gal X}
  one_mem' := ⟨one_mem _, 1, one_mem _, by simp [one_mem]⟩
  mul_mem' := by
    rintro x y ⟨xF, h, hL, hx⟩ ⟨yF, k, kL, hy⟩
    have kF := Gal_anti gL.1 kL
    refine ⟨mul_mem xF yF, h * k, mul_mem hL kL, ?_⟩
    have := mul_mem (gX.2 k⁻¹ (inv_mem kF) _ hx) hy
    convert this using 1; group
  inv_mem' := by
    rintro x ⟨xF, h, hL, hx⟩
    have hF := Gal_anti gL.1 hL
    refine ⟨inv_mem xF, h⁻¹, inv_mem hL, ?_⟩
    have := gX.2 h hF _ (inv_mem hx)
    convert this using 1; group

theorem solB : IntersectionSolubleTotallyReal₂ := by
  intro l _ F F₁ T L X r hl tr s1 sT fL fX gL gX res resL hg hc
  obtain ⟨-, -, n1, q1⟩ := s1
  obtain ⟨-, -, n2, q2⟩ := sT
  have := fL
  have LH : Gal L ≤ GaloisSubgroupProduct F L X gL gX := fun h hh => ⟨Gal_anti gL.1 hh, h, hh, by simp [one_mem]⟩
  have XH : Gal X ≤ GaloisSubgroupProduct F L X gL gX := fun x hx => ⟨Gal_anti gX.1 hx, 1, one_mem _, by simpa using hx⟩
  obtain ⟨B, fB, eB⟩ := fix _ LH
  have HF : Gal B ≤ Gal F := fun x hx => (eB ▸ hx : x ∈ GaloisSubgroupProduct F L X gL gX).1
  have nB : ((Gal B).subgroupOf (Gal F)).Normal := ⟨fun x hx g => by
    rw [Subgroup.mem_subgroupOf, eB] at hx ⊢
    obtain ⟨-, h, hL, e⟩ := hx
    have gF := g.2
    refine ⟨mul_mem (mul_mem gF x.2) (inv_mem gF), g * h * (g : G)⁻¹, gL.2 g gF h hL, ?_⟩
    have := gX.2 g gF _ e
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group⟩
  obtain ⟨m1, d1⟩ := der_le ((Gal F₁).subgroupOf (Gal F))
  obtain ⟨m2, d2⟩ := der_le ((Gal T).subgroupOf (Gal F))
  let rK : Gal F →* GL (Fin 2) (ZMod l) := MonoidHom.mk' (fun g => r g) fun a b => res.fz.1 a a.2 b b.2
  let f := (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := ZMod l)).comp rK
  have hf : derivedSeries (Gal F) (max m1 m2 + 1) ≤ f.ker := by
    rw [derivedSeries_succ]
    refine Subgroup.commutator_le.2 fun a _ b _ => ?_
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)
  have hS : Sg l ≤ ((Gal L).subgroupOf (Gal F)).map rK := fun s hs => by
    obtain ⟨g, hg', e⟩ := resL.full s (mem_SL2Subgroup.1 hs)
    exact ⟨⟨g, Gal_anti gL.1 hg'⟩, hg', e⟩
  have key : derivedSeries (Gal F) (max m1 m2 + 1) ≤ (Gal B).subgroupOf (Gal F) := fun x hx => by
    obtain ⟨y, yd, ey⟩ := le_map_derivedSeries_of_perfect rK _ (Sg l) (perf hl) hS (max m1 m2 + 1) (show rK x ∈ Sg l from hf hx)
    have yL := derivedSeries_le _ _ yd
    have zd := mul_mem (inv_mem (dS_le_derivedSeries _ _ yd)) hx
    have z1 := d1 (der_anti (by omega) zd)
    have z2 := d2 (der_anti (by omega) zd)
    have rz : r (y⁻¹ * x : Gal F).1 = 1 := by
      show rK (y⁻¹ * x) = 1
      rw [map_mul, map_inv, ey, inv_mul_cancel]
    obtain ⟨h, hL, e⟩ := hg _ ⟨z1, z2⟩ rz
    rw [Subgroup.mem_subgroupOf, eB]
    refine ⟨x.2, y * h, mul_mem yL hL, ?_⟩
    convert e using 1
    show ((y : G) * h)⁻¹ * (x : G) = h⁻¹ * ((y : G)⁻¹ * (x : G))
    group
  exact ⟨B, ⟨gal_le HF, fB, nB, sol_of _ key⟩, tr_of fB fun c cc => eB ▸ ⟨cc_mem tr cc, hc c cc⟩,
    gal_le (eB ▸ LH), gal_le (eB ▸ XH), fun g h => (eB ▸ h : g ∈ GaloisSubgroupProduct F L X gL gX).2⟩
end TotallyRealModularity.SLTwoPerfect
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup
open EllipticTateModule (IsOpenKernelHom)
open PolarisedDeformation (integralCyclotomicChar)
noncomputable section
namespace TotallyRealModularity.Kb
section
variable {A B : Type} [CommRing A] [CommRing B]
def Lo (z : A) : GL (Fin 2) A :=
  ⟨!![1, 0; z, 1], !![1, 0; -z, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def sg (A : Type) [CommRing A] : ℤˣ →* Aˣ := Units.map (Int.castRingHom A).toMonoidHom
@[simp] lemma coe_sign_unit (u : ℤˣ) : (sg A u : A) = ((u : ℤ) : A) := rfl
end
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Fld} {P : Ideal Zb} {s : Rep 2 (ZMod l)} {φ τ : G}

lemma smz {f : G → ℤ_[l]} (h : Continuous f) (n : ℕ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal N, (l : ℤ_[l]) ^ n ∣ f g - f 1 := by
  have p : (0 : ℝ) < (l : ℝ) ^ (-n : ℤ) := zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  obtain ⟨N, a, b⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1
    (h.continuousAt (x := 1) (Metric.closedBall_mem_nhds _ p))
  exact ⟨N, a, fun g hg => Ideal.mem_span_singleton.1
    ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 (b hg)))⟩

structure IsEquivariantInertiaCharacter (F : Fld) (P : Ideal Zb) (t : G → ℤ_[l]) : Prop where
  add : ∀ a ∈ Ine P ⊓ Gal F, ∀ b ∈ Ine P ⊓ Gal F, t (a * b) = t a + t b
  conj : ∀ g ∈ loc F P, ∀ a ∈ Ine P ⊓ Gal F, t (g * a * g⁻¹) = (WeilDeligneTheory.padicCyclotomicCharacter₃ l g).val * t a
  sm : ∀ n : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Ine P ⊓ Gal F, g ∈ Gal N → (l : ℤ_[l]) ^ n ∣ t g

lemma IsEquivariantInertiaCharacter.mq {t : G → ℤ_[l]} (h : IsEquivariantInertiaCharacter F P t) {B : Type} [CommRing B] (j : ℤ_[l] →+* B) {n : ℕ}
    (hn : (l : B) ^ n = 0) (c : B) (f : G → Multiplicative B) (e : ∀ g, f g = .ofAdd (c * j (t g))) :
    IsHom (Ine P ⊓ Gal F) f ∧ Sm (Ine P ⊓ Gal F) f ∧ ∀ g ∈ Ine P ⊓ Gal F, ∃ b : ℕ, f g ^ l ^ b = 1 := by
  refine ⟨fun a x b y => by simp [e, h.add a x b y, mul_add], (h.sm n).imp fun N h => ⟨h.1, fun g a b => ?_⟩,
    fun g _ => ⟨n, by rw [e, ← ofAdd_nsmul]; simp [hn]⟩⟩
  obtain ⟨w, hw⟩ := h.2 g a b
  simp [e, hw, hn]

lemma ovr (i : ZMod l →+* kl l) (h : IsOpenKernelHom (loc F P) s) : Over E (loc F P) (push i s) :=
  ⟨IsHom.push _ h.1, smooth_push_of_smooth _ (smooth_of_openKernel h), fun g _ a b => ⟨((s g).val a b).val, by
    rw [map_natCast, ← map_natCast i, ZMod.natCast_zmod_val]; rfl⟩⟩

end TotallyRealModularity.Kb
end
end
