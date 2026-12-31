import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Functoriality.SmallRank.GaloisRepresentations.LocalGlobalCompatibility.MonodromyDefs
import Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.ParahoricGenericity
import Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.FullCompatibility
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Statements
import Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.Levels
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.SortedMultisets
import Reciprocity.RegularWeight.ClassFieldTheory.AlgebraicCharacters.LocalCharacters
import Functoriality.SmallRank.NumberFields.CMFields.CMChainDegree
import Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.InducedCharacter
import Reciprocity.RegularWeight.PadicGroups.ParahoricVectors.FixedVectors
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace NormFunctor.UnipotentInertiaParameter

theorem comm_exp {A : Type} [Ring A] [Algebra ℚ A] {x a : A} (ha : IsNilpotent a) (h : Commute x a) :
    Commute x (IsNilpotent.exp a) := by
  obtain ⟨k, hk⟩ := ha
  rw [IsNilpotent.exp_eq_sum hk]
  exact Commute.sum_right _ _ _ fun i _ => (h.pow_right i).smul_right _

theorem unip_mul {A : Type} [Ring A] {a b : A} (h : Commute a b) (ha : IsNilpotent (a - 1))
    (hb : IsNilpotent (b - 1)) : IsNilpotent (a * b - 1) := by
  have e : a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) := by noncomm_ring
  have c : Commute (a - 1) (b - 1) := (h.sub_right (Commute.one_right a)).sub_left (Commute.one_left _)
  rw [e]
  exact Commute.isNilpotent_add (Commute.mul_left ((Commute.refl _).add_right c) (c.symm.add_right (Commute.refl _)))
    (Commute.isNilpotent_mul_left c hb) (Commute.isNilpotent_add c ha hb)

theorem unr_sup_wd {p n : ℕ} [Fact p.Prime] (x : WeilDeligneTheory.Pt) (ι : Ql p ≃+* ℂ) (r : Rep n (Ol p)) (hr : IsRep x.D r)
    (hp : (p : Zb) ∉ x.P) (hu : ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P, IsNilpotent ((gen r σ).val - 1)) :
    SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (WeilDeligneTheory.wdPar x ι fun g => (gen r g).val)) := by
  have := x.fd; have := x.max
  have hV := AutomorphicRepresentationsGL.Wf.wd_spec hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hr)
  set V := WeilDeligneTheory.wd x.k x.P fun g => (gen r g).val with hVd
  obtain ⟨F, t, -, -, hw⟩ := hV
  have hρ : ∀ σ : WW x.k x.P, (σ : G) ∈ LocalInertiaGroup x.k x.P → V.ρ σ = 1 := by
    intro σ hσ
    have d : deg x.k x.P σ = 0 := (mem_localInertiaGroup_iff_deg_eq_zero weil σ.2).1 hσ
    have cN : Commute (V.ρ σ) V.N := by
      have := V.rel σ; rw [d, zpow_zero, one_smul] at this; exact this
    have hN : IsNilpotent (t σ • V.N) := V.nil.smul _
    have e : (gen r σ).val = V.ρ σ * IsNilpotent.exp (t σ • V.N) := hw 0 σ hσ σ (by simp)
    have cE : Commute (V.ρ σ) (IsNilpotent.exp (-(t σ • V.N))) := comm_exp hN.neg (cN.smul_right _).neg_right
    have c1 : Commute (t σ • V.N) (IsNilpotent.exp (t σ • V.N)) := comm_exp hN (Commute.refl _)
    have cR : Commute ((gen r σ).val) (IsNilpotent.exp (-(t σ • V.N))) := by
      rw [e]
      exact cE.mul_left (comm_exp hN.neg c1.symm.neg_right)
    have e2 : V.ρ σ = (gen r σ).val * IsNilpotent.exp (-(t σ • V.N)) := by
      rw [e, mul_assoc, IsNilpotent.exp_mul_exp_neg_self hN, mul_one]
    have un : IsNilpotent (V.ρ σ - 1) := by
      rw [e2]; exact unip_mul cR (hu σ hσ) (IsNilpotent.isNilpotent_exp_sub_one hN.neg)
    obtain ⟨N', fN, hsm⟩ := V.smooth
    obtain ⟨m, hm, hmN⟩ := WeilDeligneTheory.exists_pow_Gal N' (σ : G)
    have h1 : V.ρ (σ ^ m) = 1 := hsm (σ ^ m) (by rw [Subgroup.coe_pow]; exact pow_mem hσ m)
      (by rw [Subgroup.coe_pow]; exact hmN)
    rw [map_pow] at h1
    exact WeilDeligneTheory.unip_fin un hm.ne' h1
  set V' := V.map ι.toRingHom
  have hρ' : ∀ g : WW x.k x.P, (g : G) ∈ LocalInertiaGroup x.k x.P → V'.ρ g = 1 := fun g hg => (AutomorphicRepresentationsGL.Wf.map1 _ _ g).2 (hρ g hg)
  let V0 : WeilDeligneRep₂ x.k x.P ℂ n := ⟨V'.ρ, 0, V'.smooth, IsNilpotent.zero, fun w => by simp⟩
  have u0 := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.unr_of V0 rfl hρ').1
  have hs : SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V'.par = SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V0.par :=
    (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 ((WeilDeligneTheory.P.character_par V').trans (WeilDeligneTheory.P.character_par V0).symm)
  show SymmetricPowerDeduction.Loc.Unr (SymmetricPowerDeduction.Loc.sup (l := WeilDeligneTheory.locOf x) V'.par)
  rw [hs, AutomorphicRepresentationsGL.Lc.sup_unr u0]
  exact u0

theorem z0_ex {p n : ℕ} [Fact p.Prime] (K : Fld) [NumberField K] (P : Ideal Zb) (hP : P.IsMaximal)
    (hp : (p : Zb) ∉ P) (r : Rep n (Ol p)) (hr : IsRep (Gal K) r) : ∃ Z₀ : Fld, FiniteDimensional ℚ Z₀ ∧
      ∀ σ ∈ WeilDeligneTheory.LocalInertiaGroup K P, σ ∈ Gal Z₀ → IsNilpotent ((gen r σ).val - 1) := by
  have a := (AutomorphicRepresentationsGL.Wf.wd_spec (x := PolarisedDeformation.pt K P hP) hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep (hr.mono inf_le_right))).awd
  obtain ⟨t, N₀, fN, ht, -⟩ := a.t
  refine ⟨N₀, fN, fun σ hσ hN => ?_⟩
  have e : (gen r σ).val = _ := ht σ hσ hN
  rw [e]
  exact IsNilpotent.isNilpotent_exp_sub_one ((WeilDeligneTheory.wd _ _ _).nil.smul _)

theorem unlinked_localWeilDeligneParameter_of_generic {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K L : Fld) [NumberField K] [NumberField L] (hKL : K ≤ L)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (r : Rep n (Ol p)) (hr : IsRep (Gal K) r)
    (hg : DeRhamReciprocity.IsPotentiallyGenericAt K P r) : SymmetricPowerDeduction.Loc.Unlinked (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P hP ι r) := by
  have hrL : IsRep (PolarisedDeformation.pt L P hP).D r := hr.mono (inf_le_right.trans (Gal_anti hKL))
  refine PhiModuleTheory.N.gu p n (PolarisedDeformation.pt L P hP) ι (fun g => (gen r g).val) hp hrL.2
    ⟨_, AutomorphicRepresentationsGL.Wf.wd_spec hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrL)⟩ (fun a ha b hb => gen_hom hrL.1 a ha b hb) fun T hT => ?_
  exact hg L T inferInstance fun g hg' => hT g ⟨hg'.1.1, hg'.2⟩

theorem isGenericAt_of {p n : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {K L : Fld} [NumberField K] [NumberField L] (hKL : K ≤ L)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (r : Rep n (Ol p)) (hr : IsRep (Gal L) r)
    (hE : RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P hP ι r)) : NormFunctor.IsGenericAt K P r := by
  obtain ⟨c, hc⟩ := hE
  have hrL : IsRep (PolarisedDeformation.pt L P hP).D r := hr.mono inf_le_right
  have g1 := PhiModuleTheory.N.sgs p n (PolarisedDeformation.pt L P hP) ι (fun g => (gen r g).val) (-c) hp hrL.2
    ⟨_, AutomorphicRepresentationsGL.Wf.wd_spec hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrL)⟩ (fun a ha b hb => gen_hom hrL.1 a ha b hb)
    (fun g _ => (gen r g).isUnit) (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
      simpa [sub_eq_add_neg] using hc b hb)
  intro T hT
  exact g1 T fun g hg => hT g ⟨hg.1, Gal_anti hKL hg.2⟩

theorem mem_decompositionGroup_of_mem_inertia {L : Fld} {P : Ideal Zb} {σ : G} (h : σ ∈ WeilDeligneTheory.LocalInertiaGroup L P) : σ ∈ AutomorphyLiftingStatement.loc (PolarisedDeformation.kp L) P :=
  ⟨Ideal.inertia_le_stabilizer _ h.1, Gal_anti (show PolarisedDeformation.kp L ≤ L from inf_le_left) h.2⟩

theorem place_notMem_placesAbove {p : ℕ} {L : Fld} [NumberField L] {P : Ideal Zb} {hP : P.IsMaximal} (hp : (p : Zb) ∉ P) :
    (PolarisedDeformation.pt L P hP).v ∉ UnitaryTraceFormula.ovP L p := fun h => hp (by simpa using Ideal.mem_comap.1 h)

theorem prime_notMem_place_of_ne {l b : ℕ} {L : Fld} [NumberField L] {P : Ideal Zb} {hP : P.IsMaximal} (hl : l.Prime)
    (hlP : (l : Zb) ∈ P) (hb : b.Prime) (hne : b ≠ l) : (b : 𝓞 L) ∉ (PolarisedDeformation.pt L P hP).v.asIdeal := fun h => by
  have hbP : (b : Zb) ∈ P := by have := Ideal.mem_comap.1 h; rwa [map_natCast] at this
  have c : IsCoprime (b : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hb hl).2 hne)
  obtain ⟨u, v, e⟩ := c.map (Int.castRingHom Zb)
  have : (1 : Zb) ∈ P := by
    rw [← e]; simp only [map_natCast] at hbP hlP ⊢
    exact P.add_mem (P.mul_mem_left u hbP) (P.mul_mem_left v hlP)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 this)

end NormFunctor.UnipotentInertiaParameter

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.MonodromyRankSemisimple

theorem parameterCharacter_eq_zero_of_notMem_weilGroup {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) {g : G} (hg : g ∉ x.W) : WeilDeligneTheory.chP x φ g = 0 := by
  induction φ using Multiset.induction_on with
  | empty => simp [WeilDeligneTheory.chP]
  | cons a φ ih =>
    have e : WeilDeligneTheory.chP x (a ::ₘ φ) g = a.1.1.1 g * WeilDeligneTheory.seg x a.1.2 a.2 g + WeilDeligneTheory.chP x φ g := by simp [WeilDeligneTheory.chP]
    rw [e, ih]
    obtain ⟨n, ρ, -, -, -, h⟩ := a.1.1.2
    rw [h]; simp [WeilDeligneTheory.ch, WeilDeligneTheory.subgroupExtendByZero₃, hg]

theorem supTr : RegularReciprocity.FullCompatibilityAwayFromP.SupTr := by
  intro l m _ x ι r φ hrep hl htr
  have hr : AutomorphicRepresentationsGL.IsRepQ x.D (gen r) := (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep hrep).mono inf_le_right
  refine (LocalLanglandsCorrespondence.recs.paramChar_eq_iff_support_eq _ _).1 (funext fun g => ?_)
  by_cases hg : g ∈ x.W
  · rw [← AutomorphicRepresentationsGL.PotentialAutomorphySpecializations.tr_of_par hl hr hg, htr g hg]
  · rw [parameterCharacter_eq_zero_of_notMem_weilGroup _ hg, parameterCharacter_eq_zero_of_notMem_weilGroup _ hg]

theorem lawsLoc (x : WeilDeligneTheory.Pt) : (WeilDeligneTheory.locOf x).Laws :=
  WeilDeligneTheory.laws_fin WeilDeligneTheory.weil x (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1

theorem sup_eq (h5 : RegularReciprocity.LocalGlobal₂.LocalGlobalSemisimple₂) {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {L : Fld} [NumberField L] [IsCMField L]
    (π : Cusp L (Fin n)) (r : Rep n (Ol p)) (hn : 0 < n) (ra : π.IsRegularAlgebraic) (att : AutomorphyLifting.E.IsAttachedHalfExponent π ι (hf n) r)
    (ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen r)) (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) :
    SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P hP ι r) = SymmetricPowerDeduction.Loc.sup (AutomorphyLifting.MonodromyCompatibility.recT π P hP) := by
  let FC1 : AutomorphicRepresentationsGL.FC n := ⟨L, inferInstance, π⟩
  have htr := h5 p n ι FC1 r P hP hn ⟨inferInstance, Or.inr inferInstance⟩ ra ⟨att, ss⟩ hp
  exact supTr p n (FC1.pt P hP) ι r (FC1.normalizedTwistParameter P hP) att.1 hp htr

theorem expC_rec {L : Fld} [NumberField L] {n : ℕ} (π : Cusp L (Fin n)) (hn : 0 < n) (ra : π.IsRegularAlgebraic)
    (P : Ideal Zb) (hP : P.IsMaximal) : RegularReciprocity.FullCompatibilityAwayFromP.ExponentsWithinHalf (AutomorphyLifting.MonodromyCompatibility.recT π P hP) :=
  RegularReciprocity.SphericalLocalCompatibility.regularAlgebraicParameterBound_holds n ⟨L, inferInstance, π⟩ P hP hn ra

theorem cm_of_fd {L : Fld} [NumberField L] (h : PolarisedDeformation.Fd L) : IsCMField L := LocallySymmetricDeRham.HeckeIwahoriComparison.cm_of h.1

theorem prime_under {P : Ideal Zb} (hP : P.IsMaximal) : ∃ l : ℕ, l.Prime ∧ (l : Zb) ∈ P := DworkFamily.CyclotomicCyclicStep.prime_in hP

theorem le_of_chain {K L : Fld} (h : DeRhamReciprocity.Chain K L) : K ≤ L := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans h.1

theorem semiS_of_spanR {p n : ℕ} [Fact p.Prime] {K L : Fld} {R R' : Rep n (Ol p)} (span : DeRhamReciprocity.RegularElementsSpan₂ K R R')
    (hL : ∀ g ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p g ∧ h⁻¹ * g ∈ Gal K ∧ ∀ i : Unit, R h = R g) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen R) := by
  refine DeRhamReciprocity.F.HeckePolynomialRoots₂.semisimple_of_irreducible₆ (DeRhamReciprocity.JointDensityTwoBlocks.irr_of_spans (S := (Gal L : Set G)) (fun g hg => hg) ?_)
  refine eq_top_iff.2 (span.1.symm.le.trans (Submodule.span_mono ?_))
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨h, hh, -, -, e⟩ := hL g hg.1.1
  exact ⟨h, hh, by simp only [gen, e ()]⟩

theorem rk_mon {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {K L : Fld} [NumberField K] [NumberField L] (hKL : K ≤ L)
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∉ P) (R R' : Rep n (Ol p)) (hR : IsRep (Gal L) R)
    (hR' : IsRep (Gal L) R') (h : DeRhamReciprocity.MonEq K P R R') :
    ∀ k, PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P hP)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P hP ι R') =
      PhiModuleTheory.N.rkP (WeilDeligneTheory.locOf (PolarisedDeformation.pt L P hP)) k (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L P hP ι R) := by
  obtain ⟨N, X, fN, hX⟩ := h
  intro k
  exact PhiModuleTheory.N.monEq p n (PolarisedDeformation.pt L P hP) ι _ _ (Gal N) X
    ⟨_, AutomorphicRepresentationsGL.Wf.wd_spec hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep (hR'.mono inf_le_right))⟩ ⟨_, AutomorphicRepresentationsGL.Wf.wd_spec hp (AutomorphicRepresentationsGL.Wf.isRep_genericFibre_of_isRep (hR.mono inf_le_right))⟩
    (isOpen_Gal N) (fun g hgN hgI => by
      have e := hX g ⟨⟨hgI.1, Gal_anti hKL hgI.2⟩, hgN⟩
      rw [e]; simp) k

end NormFunctor.MonodromyRankSemisimple

end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.WeilDeligneMonodromyRank
open NormFunctor.GaleRyserInequalities NormFunctor.IwahoriParahoricFixedVectors NormFunctor.UnipotentInertiaParameter NormFunctor.MonodromyRankSemisimple

def MonodromyRankBoundedBy {p n : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (R' : Rep n (Ol p)) (P₀ : Ideal Zb) :
    ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin n) → Prop := fun L' _ π =>
  ∀ hP : P₀.IsMaximal, ∀ k, jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.recT π P₀ hP)) k ≤ jordanTypePowerRank (AutomorphyLifting.MonodromyCompatibility.parameterJordanType (AutomorphyLifting.MonodromyCompatibility.localWeilDeligneParameter L' P₀ hP ι R')) k

end NormFunctor.WeilDeligneMonodromyRank

end
end
