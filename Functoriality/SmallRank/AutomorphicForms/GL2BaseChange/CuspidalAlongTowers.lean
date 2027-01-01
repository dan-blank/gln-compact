import Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.ReductionStatement
import Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.StableClassOfFields
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.HeckeCharacterAction
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeakLiftUniqueness
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Towers
import Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.NonSplitPlaces
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.DisjointQuadraticSteps
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Functoriality.SmallRank.NumberFields.BiquadraticExtensions.ImaginaryQuadraticFields
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Functoriality.SmallRank.AutomorphicForms.CMBaseChange.DecompositionGroups
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StabilizerField
import Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.KillingTameCharacters
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.SegmentParameters
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
import Functoriality.SmallRank.Curves.DiagonalCurves.CharacterCounting
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.PrincipalSeriesReduction
import Functoriality.SmallRank.Assembly.SolubleTransfers.ArtinAndTensorProducts
import Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Functoriality.SmallRank.NumberFields.Towers.CMFields
import Functoriality.SmallRank.Assembly.SolubleTransfers.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Temperedness
import Functoriality.SmallRank.Assembly.CuspForms.Main
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.PlaceComparison
import Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.CentralCharacter
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.E.TowerPatching
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
structure IsExactBaseChange₄ {K N : Fld} [NumberField K] [NumberField N] (h : K ≤ N) (a : CF K) (b : CF N) : Prop where
  unit : b.f.Unitary
  rk : b.rk = a.rk
  wbc : WBC h {a} {b}
  up : ∀ w, SphI {a} (und h w) → SphI {b} w ∧ satI {b} w = (satI {a} (und h w)).map (· ^ fd h w)
  inf : ∀ φ, isobaricInfinitesimalCharacter {b} φ = isobaricInfinitesimalCharacter {a} (φ.comp (incl h))
  dn : ∀ w, SplitIn h (und h w) → fd h w = 1 ∧ (SphI {b} w → SphI {a} (und h w))
theorem IsExactBaseChange₄.trans (I : AutomorphicTensorProduct.In) {K N P : Fld} [NumberField K] [NumberField N] [NumberField P] {h : K ≤ N} {h' : N ≤ P}
    (hb : ∀ v, (ov h v).card ≤ K.relfinrank N) (hb' : ∀ w, (ov h' w).card ≤ N.relfinrank P) (hp : 0 < N.relfinrank P)
    {a : CF K} {b : CF N} {c : CF P} (x : IsExactBaseChange₄ h a b) (y : IsExactBaseChange₄ h' b c) : IsExactBaseChange₄ (h.trans h') a c := by
  refine ⟨y.unit, y.rk.trans x.rk, ((I.wops K N h {a} {a} {b} {b}).2 x.wbc).2.2.2.2.2 P h' {c} y.wbc, fun w s => ?_, fun φ => ?_, fun w hs => ?_⟩
  · rw [AutomorphicTensorProduct.placeUnder_trans h h'] at s ⊢
    obtain ⟨s1, e1⟩ := x.up _ s
    obtain ⟨s2, e2⟩ := y.up w s1
    refine ⟨s2, ?_⟩
    rw [e2, e1, Multiset.map_map, AutomorphicTensorProduct.fd_trans h h' w]
    exact Multiset.map_congr rfl fun z _ => (pow_mul z _ _).symm
  · rw [y.inf, x.inf]; rfl
  · obtain ⟨-, sp1, sp2⟩ := (fun q => And.intro q.1 q.2) (AutomorphicTensorProduct.split_down h h' hb hb' hp (und (h.trans h') w))|>.imp_right (· hs) |> fun q => (⟨q.1, q.2.1, q.2.2⟩ : _ ∧ _ ∧ _)
    have e : und h (und h' w) = und (h.trans h') w := (AutomorphicTensorProduct.placeUnder_trans h h' w).symm
    obtain ⟨f1, d1⟩ := x.dn (und h' w) (by rw [e]; exact sp1)
    obtain ⟨f2, d2⟩ := y.dn w (sp2 _ e)
    refine ⟨by rw [AutomorphicTensorProduct.fd_trans h h' w, f1, f2], fun s => ?_⟩
    rw [← e]; exact d1 (d2 s)
end CyclicBaseChange.E.TowerPatching
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k M : Fld} [NumberField k] [NumberField M]
theorem satake_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (w : AutomorphicTensorProduct.Pl M) (s : (χ.cusp.loc (und h w)).Sph) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w).Sph ∧
      sat ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.loc w) = (sat (χ.cusp.loc (und h w))).map (· ^ fd h w) := by
  have G := BaseChangeAndInduction.Main.glob
  obtain ⟨-, Z, hZ, hp⟩ := (G k 1 χ.cusp (und h w) one_pos).2.2.2.2.2.2.2.2.2.1 s
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke] at hp
  obtain ⟨z, rfl, e⟩ := Multiset.map_eq_singleton.1 hp.symm
  have e1 : lch χ (und h w) = nu _ z := (BaseChangeAndInduction.charClass_injective e).symm
  have e2 : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ) w = nu _ z := by
    rw [localCharacter_nmH_eq_characterCompNorm rfl, e1]; exact BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow rfl z
  obtain ⟨a, b⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.sat_hecke G _ w e2
  refine ⟨a, b.trans ?_⟩
  rw [hZ]
  simp only [Multiset.map_singleton]
  rw [BaseChangeAndInduction.SupportCharacterSeparation.qv_cpow_eq_qv_placeUnder_cpow_pow h w]
theorem infinityType_heckeCharCompNorm (h : k ≤ M) (χ : Hecke k) (φ : M →+* ℂ) :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp.inf φ = χ.cusp.inf (φ.comp (incl h)) := by
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param]
  let _ := (incl h).toAlgebra
  exact congrArg _ (Hecke.hecke_norm_embeddingParam LocalCoefficients.locInf χ φ)
theorem key_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (w : AutomorphicTensorProduct.Pl M) (s : (a.f.loc (und h w)).Sph) :
    ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w).Sph ∧
      sat ((cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := by
  subst e; exact satake_heckeCharCompNorm h χ w s
theorem inf_of (h : k ≤ M) (a : CF k) (χ : Hecke k) (e : a = cf χ.cusp one_pos) (φ : M →+* ℂ) :
    (cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp one_pos : CF M).f.inf φ = a.f.inf (φ.comp (incl h)) := by
  subst e; exact infinityType_heckeCharCompNorm h χ φ
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
theorem GL2BaseChangeComposition.characterBaseChange_holds : CharacterBaseChange₂ := fun k M _ _ h A uA r1 => by
  have ex : ∀ a : CF k, ∃ χ : Hecke k, a ∈ A → a = cf χ.cusp one_pos := fun a => by
    by_cases m : a ∈ A
    · obtain ⟨⟨n, f⟩, hn⟩ := a
      obtain rfl : n = 1 := r1 _ m
      obtain ⟨χ, rfl⟩ := exists_hecke f
      exact ⟨χ, fun _ => rfl⟩
    · exact ⟨Hecke.one k, fun c => absurd c m⟩
  choose c hc using ex
  let g : CF k → CF M := fun a => cf (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (c a)).cusp one_pos
  refine ⟨A.map g, ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
    have u : (c a).cusp.Unitary := by
      have := uA a m
      rw [hc a m] at this; exact this
    exact LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u
  · unfold rank
    rw [Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a m => (r1 a m).symm)
  · intro w s
    have key : ∀ a ∈ A, ((g a).f.loc w).Sph ∧ sat ((g a).f.loc w) = (sat (a.f.loc (und h w))).map (· ^ fd h w) := fun a m =>
      key_of h a (c a) (hc a m) w (s a m)
    refine ⟨fun b hb => ?_, ?_⟩
    · obtain ⟨a, m, rfl⟩ := Multiset.mem_map.1 hb
      exact (key a m).1
    · unfold satI
      rw [Multiset.bind_map, Multiset.map_bind]
      exact Multiset.bind_congr fun a m => (key a m).2
  · intro φ
    unfold isobaricInfinitesimalCharacter
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun a m => inf_of h a (c a) (hc a m) φ
end CyclicBaseChange.E
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem ramifiedPrimeCyclicTower_mono {Z Z' : Finset (AutomorphicTensorProduct.Pl Q0)} (s : Z ⊆ Z') {k K : Fld} (t : RamifiedPrimeCyclicTower Z' k K) : RamifiedPrimeCyclicTower Z k K := by
  induction t with
  | refl => exact .refl _
  | step k' k'' d s' σ η C t hd hr ih =>
    obtain ⟨p, a, b⟩ := hr
    exact .step _ k' k'' d s' σ η C ih hd ⟨p, fun m => a (s m), b⟩
theorem exZ (L : Fld) [NumberField L] (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ Z' : Finset (AutomorphicTensorProduct.Pl Q0), Z ⊆ Z' ∧ ∀ p ∉ Z', UnrIn (rationals_le L) p := by
  have f : {p : AutomorphicTensorProduct.Pl Q0 | ¬ UnrIn (rationals_le L) p}.Finite := Filter.eventually_cofinite.1 (CMBaseChange.eventually_unramifiedIn (rationals_le L))
  refine ⟨Z ∪ f.toFinset, Finset.subset_union_left, fun p hp => ?_⟩
  by_contra c
  exact hp (Finset.mem_union_right _ (f.mem_toFinset.2 c))
theorem isBaseChangeExactAbove_sup {F L k : Fld} [NumberField F] [NumberField L] [NumberField k] [NumberField (L ⊔ k : Fld)]
    (h : F ≤ L) (h' : F ≤ k) {π : CF F} {A : Isob k} (hA : IsBaseChangeExactAbove h' π (SphI {π}) A) {A' : Isob (L ⊔ k : Fld)}
    (u : AutomorphicTensorProduct.Unit A') (r : rank A' = 2) (G : AutomorphicTensorProduct.Pl k → Prop) (hG : ∀ v, SphI {π} (und h' v) → G v)
    (e : ∀ w : AutomorphicTensorProduct.Pl (L ⊔ k : Fld), G (und le_sup_right w) → SphI A (und le_sup_right w) →
      SphI A' w ∧ satI A' w = (satI A (und le_sup_right w)).map (· ^ fd le_sup_right w))
    (ei : ∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl (le_sup_right : k ≤ L ⊔ k)))) :
    IsBaseChangeExactAbove (h.trans le_sup_left) π (SphI {π}) A' := by
  refine ⟨u, r, fun w s => ?_, fun φ => ?_⟩
  · have e1 : und (h.trans le_sup_left : F ≤ L ⊔ k) w = und h' (und (le_sup_right : k ≤ L ⊔ k) w) :=
      BaseChangeAndInduction.placeUnder_trans₂ h' le_sup_right w
    have e2 : fd (h.trans le_sup_left : F ≤ L ⊔ k) w = fd h' (und (le_sup_right : k ≤ L ⊔ k) w) * fd (le_sup_right : k ≤ L ⊔ k) w :=
      BaseChangeAndInduction.fd_trans h' le_sup_right w
    rw [e1] at s
    obtain ⟨a, b⟩ := hA.2.2.1 _ s
    obtain ⟨c, d⟩ := e w (hG _ s) a
    refine ⟨c, d.trans ?_⟩
    rw [b, Multiset.map_map, e1, e2]
    exact Multiset.map_congr rfl fun x _ => (pow_mul _ _ _).symm
  · rw [ei, hA.2.2.2]; rfl
end CyclicBaseChange.E.GL2BaseChangeComposition
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction GL2BaseChangeComposition
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := by
  intro F L _ _ h π tr rk un B Z hB
  obtain ⟨N, _, R, gN, hR, H⟩ := d F L h π tr rk un
  obtain ⟨Z', sZ, uZ⟩ := exZ L Z
  obtain ⟨k, _, _, h', bk, tw, sp, via, dec⟩ := f F N R B Z' tr gN fun v hv =>
    ⟨fun m => (hR v).1 m (hB v hv).1, fun m => (hR _).1 m ((hB v hv).2)⟩
  obtain ⟨h'', _, twL, ⟨n, tn⟩, -, -⟩ := t F k L h Z' uZ tw
  refine ⟨k, inferInstance, inferInstance, h', ?_⟩
  obtain ⟨A, iA, hA⟩ := H k h' n bk tn via dec
  have uA := iA.1
  rcases hA with ⟨D, rfl, hS⟩ | r1
  · obtain ⟨A', u', r', e', i'⟩ := c k bk D (L ⊔ k) le_sup_right (fun v hv => (hS v hv).2)
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' r' (· ∉ D.Sig)
      (fun v s m => (hR _).1 (hS v m).1 s) (fun w g _ => e' w g) i'⟩
  · obtain ⟨A', u', r', e', i'⟩ := characterBaseChange_holds k (L ⊔ k) le_sup_right A uA r1
    exact ⟨A', ramifiedPrimeCyclicTower_mono sZ tw, sp, isBaseChangeExactAbove_sup h h' iA u' (r'.trans iA.2.1) (fun _ => True) (fun _ _ => trivial)
      (fun w _ s => e' w s) i'⟩
end CyclicBaseChange.E
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem under_place_of_prime_eq (h : k ≤ k') (P hP) : und h (PolarisedDeformation.pt k' P hP).v = (PolarisedDeformation.pt k P hP).v := CMBaseChange.und_eq_of_under_eq h P _ _ rfl rfl

end

theorem twN {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : ∃ n, SolubleTowers.PrimeCyclicTowerLe n F k := by
  induction t with
  | refl => exact ⟨0, .refl _ _⟩
  | step k' k'' d s σ η C t hd r ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨n + 1, .step n _ _ _ d s σ η C h hd⟩

theorem le_of_ramifiedPrimeCyclicTower {Z F k} (t : RamifiedPrimeCyclicTower Z F k) : F ≤ k := by
  obtain ⟨n, h⟩ := twN t
  exact (SolubleTowers.twF.1 n F k h).1

theorem ramifiedPrimeCyclicTower_trans {Z F k k'} (t : RamifiedPrimeCyclicTower Z F k) (t' : RamifiedPrimeCyclicTower Z k k') : RamifiedPrimeCyclicTower Z F k' := by
  induction t' with
  | refl => exact t
  | step k' k'' d s σ η C _ hd r ih => exact .step _ _ _ d s σ η C ih hd r

end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
theorem ex_aux (k : Fld) [NumberField k] [IsCMField k] {d : ℕ} (hd : d.Prime) (S : Finset (AutomorphicTensorProduct.Pl k)) (Z : Finset (AutomorphicTensorProduct.Pl Q0)) :
    ∃ (p : AutomorphicTensorProduct.Pl k) (η : Chr (ptV k p)), Split p ∧ p ∉ S ∧ und (rationals_le k) p ∉ Z ∧ Continuous η ∧ η ^ d = 1 ∧
      ∃ u : (ptV k p).Kˣ, ‖(u : (ptV k p).K)‖ = 1 ∧ η u ≠ 1 := by
  have : Fact d.Prime := ⟨hd⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  have fc := fd_cyc hd.pos
  obtain ⟨B, hB, -, hB'⟩ := WeilDeligneTheory.B.exists_B S (m := 1) one_ne_zero
  obtain ⟨B', hC, -, hC'⟩ := WeilDeligneTheory.B.exists_B Z (m := 1) one_ne_zero
  obtain ⟨Q, hQ, o, sp, -⟩ := exists_t (WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂) (k := Q0) (N := k ⊔ cyc d) bot_le (B ∪ B' ∪ d.primeFactors)
    (fun p hp => by
      simp only [Finset.mem_union] at hp
      rcases hp with (h | h) | h
      exacts [hB p h, hC p h, Nat.prime_of_mem_primeFactors h]) 0
  have sp' : ∀ g ∈ Dec Q, g ∈ Gal k ∧ g ∈ Gal (cyc d) := fun g hg => mem_Gal_sup.1 (sp ⟨hg, SolubleTowers.ImaginaryQuadraticFields.gal_q0 g⟩)
  have dv := SolubleTowers.FrobeniusMatching.norm_mod (K := k) hQ d hd.pos (fun p hp => o p (by simp [Finset.mem_union, hp, -Nat.mem_primeFactors]))
    fun g hg => (sp' g hg.1).2
  obtain ⟨χ, -, hχ⟩ := PolarisedDeformation.b1b.ex_chi (ptV k (PolarisedDeformation.pt k Q hQ).v) dv
  obtain ⟨u, u0, u1⟩ := hχ (Multiplicative.ofAdd 1)
  refine ⟨(PolarisedDeformation.pt k Q hQ).v, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d).comp χ, (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.split_iff k Q).2 fun g hg => (sp' g hg.1).1,
    (hB' Q fun p hp => o p (by simp [hp])).1, ?_, ?_, ?_, u, ?_, fun e => ?_⟩
  · rw [under_place_of_prime_eq]; exact (hC' Q fun p hp => o p (by simp [hp])).1
  · refine continuous_of_continuousAt_one _ (continuousAt_const.congr (f := fun _ => 1) ?_)
    filter_upwards [WeilDeligneTheory.pow_nhds (PolarisedDeformation.pt k Q hQ).v hd.ne_zero] with a ⟨y, e⟩
    show 1 = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)
    rw [e, map_pow, WeilDeligneTheory.pow_r, map_one]
  · ext a
    show ((AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ a)) ^ d : ℂˣ).1 = 1
    rw [← map_pow, WeilDeligneTheory.pow_r, map_one]; rfl
  · rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, u0, neg_zero, zpow_zero]
  · have e' : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d (χ u) = AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc d 1 := e.trans (map_one _).symm
    have := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective d e'
    rw [u1] at this
    exact one_ne_zero (Multiplicative.ofAdd.injective (this.trans ofAdd_zero.symm))

theorem step0 {F N k : Fld} [NumberField N] [NumberField k] [IsCMField k] (g : GalOver F N) (hk : F ≤ k) (hU : IsUnramifiedCMField k)
    (Z : Finset (AutomorphicTensorProduct.Pl Q0)) (T U : Finset (AutomorphicTensorProduct.Pl k)) (hT : ∀ v ∈ T, Split v ∧ AutomorphicTensorProduct.cv v ∉ T ∧ v ∉ U ∧ AutomorphicTensorProduct.cv v ∉ U)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (s σ ξ : _) (C : CycExt k k' d s σ ξ), Ok C.le ∧
      (∃ p, und (rationals_le k) p ∉ Z ∧ ¬ ξ.Unr p) ∧ (∀ v ∈ U, SplitIn C.le v) ∧
      ∀ Q hQ, (PolarisedDeformation.pt k Q hQ).v ∈ T → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q := by
  have cvv : ∀ v : AutomorphicTensorProduct.Pl k, AutomorphicTensorProduct.cv (AutomorphicTensorProduct.cv v) = v := fun v => by
    have h := (AutomorphicTensorProduct.splitF k k k le_rfl le_rfl).2.2.2.2
    exact (h.1 v).1
  obtain ⟨p, τ, ps, pS, pZ, τc, τd, u, un, τu⟩ := ex_aux k hd (T ∪ U ∪ (T ∪ U).image AutomorphicTensorProduct.cv) Z
  have p1 : p ∉ T ∪ U := fun h => pS (Finset.mem_union_left _ h)
  have p2 : AutomorphicTensorProduct.cv p ∉ T ∪ U := fun h => pS (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, cvv p⟩))
  have hex : ∀ v : AutomorphicTensorProduct.Pl k, ∃ η : Chr (ptV k v), Continuous η ∧ η ^ d = 1 ∧ (η ≠ 1 → v ∈ T ∨ v = p) ∧
      (v = p → ∃ u : (ptV k v).Kˣ, ‖(u : (ptV k v).K)‖ = 1 ∧ η u ≠ 1) ∧ (v ∈ T →
      ∀ (k' : Fld) [NumberField k'] s σ ξ (C : CycExt k k' d s σ ξ), ξ.loc v = η → ∀ (Q : Ideal Zb), Q.IsMaximal →
        Q.under (𝓞 k) = v.asIdeal → relDecompGroup N k Q = H₀ → ¬ H₀ ≤ relDecompGroup N k' Q) := fun v => by
    by_cases e : v = p
    · subst e
      exact ⟨τ, τc, τd, fun _ => .inr rfl, fun _ => ⟨u, un, τu⟩, fun h => (p1 (Finset.mem_union_left _ h)).elim⟩
    by_cases hv : v ∈ T ∧ ∃ Q : Ideal Zb, Q.IsMaximal ∧ Q.under (𝓞 k) = v.asIdeal ∧ relDecompGroup N k Q = H₀
    · obtain ⟨m, Q, hQ, ho, e'⟩ := hv
      obtain ⟨η, a, b, c'⟩ := CMBaseChange.not_le_relDecompGroup_of_eq g hk hd φ hφ hg v Q hQ ho e'
      exact ⟨η, a, b, fun _ => .inl m, fun h => (e h).elim, fun _ => c'⟩
    · exact ⟨1, continuous_const, MonoidHom.ext fun a => by simp, fun h => (h rfl).elim, fun h => (e h).elim,
        fun m _ _ _ _ _ _ _ Q hQ ho e' => (hv ⟨m, Q, hQ, ho, e'⟩).elim⟩
  choose η h1 h2 h3 h4 h5 using hex
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, hOk, -, hloc⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds k d k (insert p (T ∪ U)) η hU hd inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ fun v _ => ⟨h1 v, h2 v, fun n => by
      rcases h3 v n with m | rfl
      · obtain ⟨a, b, -, c⟩ := hT v m
        refine ⟨a, fun h => ?_⟩
        rcases Finset.mem_insert.1 h with e | h
        · exact p2 (by rw [← e, cvv]; exact Finset.mem_union_left _ m)
        · exact (Finset.mem_union.1 h).elim b c
      · exact ⟨ps, fun h => (Finset.mem_insert.1 h).elim ps p2⟩⟩
  refine ⟨k', i₁, i₂, s, σ, ξ, C, hOk, ⟨p, pZ, fun c => ?_⟩, fun v hv => ?_, fun Q hQ m => ?_⟩
  · obtain ⟨u, a, b⟩ := h4 p rfl
    exact b (by rw [← hloc p (Finset.mem_insert_self _ _)]; exact c u a)
  · refine ((AutomorphicTensorProduct.places k k' d s σ ξ C hd v).2.1).2 ((hloc v (by simp [hv])).trans ?_)
    by_contra n
    rcases h3 v n with m | rfl
    · exact (hT v m).2.2.1 hv
    · exact p1 (Finset.mem_union_right _ hv)
  · exact h5 _ m k' s σ ξ C (hloc _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ m))) Q hQ rfl
end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.PrescribedDecompositionChoice
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂)
open CMBaseChange (relDecompGroup)
structure TowerBaseChangeData₂ {F : Fld} [NumberField F] (R B : Finset (AutomorphicTensorProduct.Pl F)) where
  k : Fld
  [nf : NumberField k]
  [cm : IsCMField k]
  h : F ≤ k
  unr : IsUnramifiedCMField k
  sp : ∀ w, und h w ∈ R → Split w
  spl : ∀ v ∈ B, SplitIn h v
attribute [instance] TowerBaseChangeData₂.nf TowerBaseChangeData₂.cm
variable {F N : Fld} [NumberField F] [NumberField N] {R B : Finset (AutomorphicTensorProduct.Pl F)} (Z : Finset (AutomorphicTensorProduct.Pl Q0))
def Rel (a b : TowerBaseChangeData₂ R B) : Prop := Tower (ovr (↑R : Set (AutomorphicTensorProduct.Pl F))) a.k b.k ∧ RamifiedPrimeCyclicTower Z a.k b.k
variable {Z}
theorem Rel.trans {a b c : TowerBaseChangeData₂ R B} (h : Rel Z a b) (h' : Rel Z b c) : Rel Z a c :=
  ⟨(AutomorphicTensorProduct.towerF _ _ _ h.1).2.1 _ h'.1, ramifiedPrimeCyclicTower_trans h.2 h'.2⟩
theorem Rel.le {a b : TowerBaseChangeData₂ R B} (h : Rel Z a b) : a.k ≤ b.k := le_of_ramifiedPrimeCyclicTower h.2

theorem mem_ovr_iff_und_mem {k : Fld} [NumberField k] (h : F ≤ k) (P hP) : P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)) ↔ und h (PolarisedDeformation.pt k P hP).v ∈ R := by
  rw [under_place_of_prime_eq]
  refine ⟨fun ⟨_, v, hv, e⟩ => ?_, fun m => ⟨hP, _, m, rfl⟩⟩
  rwa [show (PolarisedDeformation.pt F P hP).v = v from HeightOneSpectrum.ext e]

variable (Z)
theorem step1 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    (T : Finset (AutomorphicTensorProduct.Pl a.k)) (hT : ∀ v ∈ T, und a.h v ∈ R ∧ AutomorphicTensorProduct.cv v ∉ T)
    {H₀ : Subgroup G} {d : ℕ} (hd : d.Prime) (φ : H₀ →* Multiplicative (ZMod d)) (hφ : ∀ h : H₀, (h : G) ∈ Gal N → φ h = 1)
    (hg : ∃ g, φ g ≠ 1) : ∃ b, Rel Z a b ∧ ∀ Q hQ, (PolarisedDeformation.pt a.k Q hQ).v ∈ T → relDecompGroup N a.k Q = H₀ → ¬ H₀ ≤ relDecompGroup N b.k Q := by
  have mU : ∀ w, w ∈ B.biUnion (ov a.h) ↔ und a.h w ∈ B := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  obtain ⟨k', i₁, i₂, s, σ, ξ, C, ok, r, sU, key⟩ := step0 g a.h a.unr Z T (B.biUnion (ov a.h)) (fun v hv => by
    obtain ⟨m, c⟩ := hT v hv
    refine ⟨a.sp v m, c, fun h => (hB _ ((mU v).1 h)).1 m, fun h => ?_⟩
    rw [mU] at h
    rcases tc with t | t
    · rw [SolubleTowers.Tc.placeBelow_conjPlace₂ a.h t] at h
      exact (hB _ h).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace] at h
      have := (hB _ h).2
      have e := (AutomorphicTensorProduct.splitF F F F le_rfl le_rfl).2.2.2.2
      rw [(e.1 _).1] at this
      exact this m) hd φ hφ hg
  have sf := AutomorphicTensorProduct.splitF F a.k k' a.h C.le
  refine ⟨⟨k', a.h.trans C.le, ok.1, fun w hw => ?_, fun v hv => ?_⟩, ⟨.step _ _ _ d s σ ξ C (.refl _) hd ok.1 fun v => ?_,
    .step _ _ _ d s σ ξ C (.refl _) hd r⟩, key⟩
  · rw [(sf.1 w).1] at hw
    have e := (AutomorphicTensorProduct.splitF a.k k' k' C.le le_rfl).2.2.2.2
    exact e.2.2 w (a.sp _ hw)
  · exact (sf.2.1 v).2.2 (a.spl v hv) fun w hw => sU w ((mU w).2 (hw ▸ hv))
  · by_cases c : Split v
    · exact .inl c
    refine .inr (.inr ⟨(ok.2 v).resolve_left c, Set.disjoint_left.2 fun P ⟨hP, w, hw, e⟩ m => c (a.sp v ?_)⟩)
    obtain rfl : w = v := hw
    have := (mem_ovr_iff_und_mem a.h P hP).1 m
    rwa [show (PolarisedDeformation.pt a.k P hP).v = w from HeightOneSpectrum.ext e] at this

theorem step2 (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B)
    {P₀ : Ideal Zb} (h₀ : P₀.IsMaximal) (ne : relDecompGroup N a.k P₀ ≠ Gal N)
    (mx : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), relDecompGroup N a.k P₀ ≤ relDecompGroup N a.k P → relDecompGroup N a.k P = relDecompGroup N a.k P₀) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), ¬ relDecompGroup N a.k P₀ ≤ relDecompGroup N b.k P := by
  obtain ⟨d, hd, φ, hφ, hg⟩ := CMBaseChange.exists_prime_order_character_relDecompGroup g a.h P₀ h₀ ne
  have mS : ∀ w, w ∈ R.biUnion (ov a.h) ↔ und a.h w ∈ R := fun w => by simp [BaseChangeAndInduction.mem_placesOver₆]
  have e := (AutomorphicTensorProduct.splitF a.k a.k a.k le_rfl le_rfl).2.2.2.2
  obtain ⟨T, t1, t2, t3⟩ := CMBaseChange.exists_half_of_involution AutomorphicTensorProduct.cv (fun v => (e.1 v).1) (R.biUnion (ov a.h)) fun v hv => a.sp v ((mS v).1 hv)
  obtain ⟨b, ab, kb⟩ := step1 Z g tc hB a T (fun v hv => ⟨(mS v).1 (t1 hv), t2 v hv⟩) hd φ hφ hg
  have mT : ∀ w, w ∈ (R.biUnion (ov a.h) \ T).biUnion (ov ab.le) ↔ und ab.le w ∈ R.biUnion (ov a.h) ∧ und ab.le w ∉ T :=
    fun w => by rw [← Finset.mem_sdiff]; simp only [Finset.mem_biUnion (t := ov ab.le), BaseChangeAndInduction.mem_placesOver₆, exists_eq_right']
  obtain ⟨c, bc, kc⟩ := step1 Z g tc hB b ((R.biUnion (ov a.h) \ T).biUnion (ov ab.le)) (fun w hw => by
    obtain ⟨m, n⟩ := (mT w).1 hw
    refine ⟨?_, fun h => ((mT _).1 h).2 ?_⟩
    · rw [show und b.h w = und a.h (und ab.le w) from BaseChangeAndInduction.placeUnder_trans₂ a.h ab.le w]; exact (mS _).1 m
    · rw [AutomorphicTensorProduct.placeBelow_conjPlace]; exact (t3 _ m).resolve_left n) hd φ hφ hg
  refine ⟨c, ab.trans bc, fun P hP l => ?_⟩
  have l1 := l.trans (CMBaseChange.relDecompGroup_anti N bc.le P)
  have l2 := CMBaseChange.relDecompGroup_anti N ab.le P
  have e0 := mx P hP (l1.trans l2)
  by_cases m : (PolarisedDeformation.pt a.k P hP.1).v ∈ T
  · exact kb P hP.1 m e0 l1
  · refine kc P hP.1 ((mT _).2 ?_) (le_antisymm (l2.trans e0.le) l1) l
    rw [under_place_of_prime_eq]
    exact ⟨(mS _).2 ((mem_ovr_iff_und_mem a.h P hP.1).1 hP), m⟩

theorem ind (g : GalOver F N) (tc : IsTotallyRealOrCM₂ F) (hB : ∀ v ∈ B, v ∉ R ∧ ∀ [IsCMField F], AutomorphicTensorProduct.cv v ∉ R) (a : TowerBaseChangeData₂ R B) :
    ∃ b, Rel Z a b ∧ ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal b.k ≤ Gal N := by
  induction hm : {H : Subgroup G | Gal N ≤ H ∧ ∃ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), H ≤ relDecompGroup N a.k P}.ncard
    using Nat.strong_induction_on generalizing a with | _ m ih => ?_
  by_cases hall : ∀ P ∈ ovr (↑R : Set (AutomorphicTensorProduct.Pl F)), Dec P ⊓ Gal a.k ≤ Gal N
  · exact ⟨a, ⟨.refl _, .refl _⟩, hall⟩
  push Not at hall
  obtain ⟨P₁, h₁, hne⟩ := hall
  obtain ⟨P₀, h₀, ne, mx⟩ := CMBaseChange.exists_maximal_relDecompGroup h₁ hne
  obtain ⟨b, ab, key⟩ := step2 Z g tc hB a h₀.1 ne mx
  have : (Gal N).FiniteIndex := gal_fi inferInstance
  obtain ⟨c, bc, h⟩ := ih _ (hm ▸ Set.ncard_lt_ncard ⟨fun H ⟨h1, P, hP, h2⟩ => ⟨h1, P, hP, h2.trans (CMBaseChange.relDecompGroup_anti N ab.le P)⟩,
    fun hsub => by
      obtain ⟨-, P, hP, h⟩ := hsub ⟨CMBaseChange.gal_le_relDecompGroup N a.k P₀, P₀, h₀, le_rfl⟩
      exact key P hP h⟩ ((CMBaseChange.finite_subgroups_ge_of_finiteIndex (Gal N)).subset fun H h => h.1)) b rfl
  exact ⟨c, ab.trans bc, h⟩

end CyclicBaseChange.E.PrescribedDecompositionChoice
end
end
section
open NumberField Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.GL2BaseChangeComposition
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem card_over {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (τ : k →+* ℂ) :
    (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (incl h) = τ).card = k.relfinrank K := by
  letI : Algebra k K := (incl h).toAlgebra
  letI : Algebra k ℂ := τ.toAlgebra
  haveI : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  rw [(CharactersWithLocalConditions.relfinrank_eq h).1, ← BaseChangeAndInduction.Q.finrank_eq h]
  rw [← AlgHom.card k K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }
variable {k K : Fld} [NumberField k] [NumberField K]
end CyclicBaseChange.E.GL2BaseChangeComposition
end
end
namespace CyclicBaseChange.E
theorem fam (f : PrescribedDecompositionFields) (t : TowerTranslation) (d : BaseChangeDichotomy) (c : BaseChangeToSplittingField) : BaseChangeFamilyExists := GL2BaseChangeComposition.baseChangeFamilyExists_of_dichotomy f t d c
end CyclicBaseChange.E
