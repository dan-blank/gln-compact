import Functoriality.SmallRank.AutomorphicForms.RamanujanGL6GL7.AbstractStatement
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.ModelStatement
import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclicTowers
import Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Functoriality.SmallRank.AutomorphicForms.Temperedness.IsobaricTensorProducts
import Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Functoriality.SmallRank.AutomorphicForms.Ramanujan.TensorPowers
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
abbrev qq (k : Fld) [NumberField k] (v : AutomorphicTensorProduct.Pl k) : ℝ := SymplecticTransfer.qv v
def RankinSelbergRegularity : Prop := AllK fun k _ => PlaceNormCondition (qq k) ∧ ∀ ρ ρ' : CF k, ρ.f.Unitary → ρ'.f.Unitary →
  Reg (qq k) (fun v => tens (satI {ρ} v) (cj (satI {ρ'} v))) (if ρ = ρ' then 1 else 0) ∧ (2 ≤ ρ.rk → Ent (qq k) (satI {ρ}))
def AsaiRegularity : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] s σ η (_ : CycExt k k' 2 s σ η),
  (∀ᶠ v in cofinite, A.cx η v = 1 ∨ A.cx η v = -1) ∧ ∀ ρ : CF k, ρ.f.Unitary → twI η {ρ} ≠ {ρ} →
    ∃ a ≤ 1, Reg (qq k) (fun v => s2 (A.cx η v) (satI {ρ} v)) a ∧ (a = 1 → dualI {ρ} = {ρ} ∨ dualI {ρ} = twI η {ρ})
end CyclicBaseChange.RamanujanGL6
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace TensorSquareSelfDual
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem twistOrbit_two (η : Hecke k) (X : Isob k) : twistOrbitSum η 2 X = X + twI η X := by
  have e1 : η.pow ((1 : ℕ) : ℤ) = η := Hecke.ext' fun x => by simp [Hecke.pow]
  have e0 : twI (η.pow ((0 : ℕ) : ℤ)) X = X := by
    refine (Multiset.map_congr rfl fun π _ => ?_).trans (Multiset.map_id' X)
    rw [AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.tw_one _ fun _ => by simp [Hecke.pow]]
    rfl
  rw [twistOrbitSum, Finset.sum_range_succ, Finset.sum_range_one, e0, e1]
theorem heckeValue_one (v : AutomorphicTensorProduct.Pl k) : A.cx (Hecke.one k) v = 1 :=
  congrArg Units.val (Hecke.loc_apply (Hecke.one k) v (SymplecticTransfer.unif v))
theorem unitary_hecke_one₃ : UH (Hecke.one k) := fun a => by
  show ‖(((1 : _ →* ℂˣ) a : ℂˣ) : ℂ)‖ = 1
  simp
theorem eventually_forall_places_over (h : k ≤ k') {p : AutomorphicTensorProduct.Pl k' → Prop} (H : ∀ᶠ w in cofinite, p w) : ∀ᶠ v in cofinite, ∀ w ∈ ov h v, p w := by
  filter_upwards [((Filter.eventually_cofinite.1 H).image (und h)).compl_mem_cofinite] with v hv w hw
  by_contra c
  exact hv ⟨w, c, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw⟩
theorem sign (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite,
    (A.cx η v = 1 ∧ ∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le v = {w₁, w₂} ∧ ∀ w ∈ ov C.le v, fd C.le w = 1) ∨
    (A.cx η v = -1 ∧ ∃ w, ov C.le v = {w} ∧ fd C.le w = 2) := by
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η] with v hur
  rcases BaseChangeAndInduction.UnitarityOfLifts.place_cases hP C Nat.prime_two v hur with ⟨-, e, hc, hf⟩ | ⟨w, hw, hf, e⟩
  · obtain ⟨w₁, w₂, ne, e'⟩ := Finset.card_eq_two.1 hc
    exact .inl ⟨e, w₁, w₂, ne, e', hf⟩
  · exact .inr ⟨e.eq_neg_one_of_two_right, w, hw, hf⟩
theorem as_eq (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {X : Isob k} {X' : Isob k'} (W : WBC C.le X X') :
    ∀ᶠ v in cofinite, ∀ x, (CMBaseChange.asE C.le X' v).eval x = eul (s2 (A.cx η v) (satI X v)) x := by
  filter_upwards [sign hP C, eventually_forall_places_over C.le W] with v hv hw x
  rw [CMBaseChange.asaiEuler_eq_asaiFactor_satake]
  rcases hv with ⟨e, w₁, w₂, ne, e', hf⟩ | ⟨e, w, e', hf⟩
  · have m : ∀ w ∈ ov C.le v, satI X' w = satI X v := fun w m => by
      rw [hw w m, hf w m, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m]; simp
    rw [CMBaseChange.asaiFactor_split _ _ v ne e', m w₁ (by rw [e']; simp), m w₂ (by rw [e']; simp), e, split]
  · have m : w ∈ ov C.le v := by rw [e']; simp
    rw [CMBaseChange.asaiFactor_of_unique_place _ _ v e', hw w m, hf, BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m, e, inert]
theorem lq_of (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {X : Isob k} {ρ' : CF k'} (W : WBC C.le X {ρ'}) :
    ∀ᶠ S in atTop, ∀ R, A.AsL C.le ρ' (A.cx (Hecke.one k)) S R → IsEntireNonvanishingPartialL (qq k) (fun v => s2 (A.cx η v) (satI X v)) S R := by
  filter_upwards [eventually_ge_atTop (Filter.eventually_cofinite.1 (as_eq hP C W)).toFinset] with S hS R ⟨f, x₀, d, n, H⟩
  refine ⟨f, x₀, d, n, fun z hz => ?_⟩
  obtain ⟨a, ha, e⟩ := H z hz
  refine ⟨a, ?_, e⟩
  convert ha using 3 with v
  have : ∀ x, (CMBaseChange.asE C.le {ρ'} v.1).eval x = eul (s2 (A.cx η v.1) (satI X v.1)) x := by
    by_contra c
    exact v.2 (hS ((Set.Finite.mem_toFinset _).2 c))
  rw [this, heckeValue_one, one_mul]
theorem self_dual (I : AutomorphicTensorProduct.In) (C : CycExt k k' 2 s σ η) {ρ' : CF k'} (u : ρ'.f.Unitary) (c : BaseChangeAndInduction.cjI σ {ρ'} = {ρ'})
    (h : A.IsConjugateSelfDualTwist₂ (fun _ => True) C.le σ ρ' (A.cx (Hecke.one k)) 0) : dualI {ρ'} = {ρ'} := by
  have U : AutomorphicTensorProduct.Unit ({ρ'} : Isob k') := fun π m => by rw [Multiset.mem_singleton.1 m]; exact u
  refine I.smo k' _ _ (fun π m => ?_) U ?_
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
    exact (U b hb).dual
  filter_upwards [h, BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ'] with w hw sp
  have e := hw trivial
  have e2 : satI {ρ'} (CMBaseChange.tau σ w) = satI {ρ'} w := by
    conv_lhs => rw [← c]
    simp only [satI, BaseChangeAndInduction.cjI, Multiset.map_singleton, Multiset.singleton_bind]
    exact (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp ρ'.f ρ'.2 u σ w sp).2
  rw [e2, heckeValue_one] at e
  simp only [one_pow, one_mul, Multiset.map_id', Complex.ofReal_zero, zero_mul, Complex.cpow_zero] at e
  rw [e]
  simp only [satI, dualI, Multiset.map_singleton, Multiset.singleton_bind]
  exact (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp ρ'.f ρ'.2 u w sp).2
end TensorSquareSelfDual
open TensorSquareSelfDual
end CyclicBaseChange.RamanujanGL6
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CuspFormSystem
section congr
variable {P : Type} {q : P → ℝ} {T T' : P → Multiset ℂ}
theorem isPartialEulerProduct_congr₂ {S : Finset P} {f : ℂ → ℂ} (e : ∀ v ∉ S, T v = T' v) (h : IsPartialEulerProduct q T S f) : IsPartialEulerProduct q T' S f := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, fun z hz => ?_⟩
  have t : (fun v : {v // v ∉ S} => (eul (T' v) ((q v : ℂ) ^ (-z)))⁻¹) = fun v : {v // v ∉ S} => (eul (T v) ((q v : ℂ) ^ (-z)))⁻¹ :=
    funext fun v => by rw [e v.1 v.2]
  rw [t]; exact hx z hz
theorem fin_set (h : ∀ᶠ v in cofinite, T v = T' v) : ∀ᶠ S : Finset P in atTop, ∀ v ∉ S, T v = T' v := by
  have hf : {v | ¬ T v = T' v}.Finite := h
  filter_upwards [eventually_ge_atTop hf.toFinset] with S hS v hv
  by_contra n
  exact hv (hS (hf.mem_toFinset.2 n))
theorem ord_congr {s : ℝ} {m : ℕ} (h : Ord q T s m) (e : ∀ᶠ v in cofinite, T v = T' v) : Ord q T' s m := by
  unfold Ord at *
  filter_upwards [h, fin_set e] with S a hS
  obtain ⟨f, c, b, d, g, i⟩ := a
  exact ⟨f, c, isPartialEulerProduct_congr₂ hS b, d, g, i⟩
theorem reg_congr {m : ℕ} (h : Reg q T m) (e : ∀ᶠ v in cofinite, T v = T' v) : Reg q T' m :=
  ⟨ord_congr h.1 e, fun s hs => ord_congr (h.2 s hs) e⟩
end congr
theorem conjMultiset_conjMultiset₂ (t : Multiset ℂ) : cj (cj t) = t := by simp [cj, Multiset.map_map]
theorem tens_sc (t s : Multiset ℂ) (c : ℂ) : tens (t.map (· * c)) s = sc c (tens t s) := by
  simp only [tens, sc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun a _ => Multiset.map_congr rfl fun b _ => ?_
  ring
variable {k : Fld} [NumberField k]
theorem spherical_singleton_iff₃ {ρ : CF k} {v : AutomorphicTensorProduct.Pl k} : SphI {ρ} v ↔ (ρ.f.loc v).Sph := by simp [SphI]
theorem satake_singleton₄ (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) : satI {ρ} v = sat (ρ.f.loc v) := by simp [satI]
def dF (ρ : CF k) : CF k := cf ρ.f.dual ρ.2
def tF (η : Hecke k) (ρ : CF k) : CF k := cf (ρ.f.tw η) ρ.2
theorem dualI1 (ρ : CF k) : dualI {ρ} = {dF ρ} := by simp [dualI, dF]
theorem twist_singleton (η : Hecke k) (ρ : CF k) : twI η {ρ} = {tF η ρ} := by simp [twI, tF]
theorem dualForm_dualForm (ρ : CF k) : dF (dF ρ) = ρ := by
  obtain ⟨⟨n, f⟩, h⟩ := ρ
  simp only [dF, cf, CF.f]
  congr 2
  exact Cusp.dual_dual f
theorem unitary_dualForm {ρ : CF k} (u : ρ.f.Unitary) : (dF ρ).f.Unitary := Cusp.Unitary.dual u
theorem spherical_dualForm (I : AutomorphicTensorProduct.In) {ρ : CF k} (u : ρ.f.Unitary) {v : AutomorphicTensorProduct.Pl k} (s : (ρ.f.loc v).Sph) : ((dF ρ).f.loc v).Sph :=
  (BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp ρ.f ρ.2 u v s).1
theorem loc_ev (I : AutomorphicTensorProduct.In) (ρ : CF k) (u : ρ.f.Unitary) : ∀ᶠ v in cofinite, (satI {ρ} v).card = ρ.rk ∧
    (∀ a ∈ satI {ρ} v, a ≠ 0 ∧ ‖a‖ ^ 2 < SymplecticTransfer.qv v) ∧ cj (satI {ρ} v) = (satI {ρ} v).map (·⁻¹) ∧ satI {dF ρ} v = cj (satI {ρ} v) := by
  filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.glob_sph I.glob ρ] with v s
  have e := (I.exp k _ ρ.f v ρ.2 u).1 s
  have d := BaseChangeAndInduction.UnitarityOfLifts.sat_dual I.glob I.exp ρ.f ρ.2 u v s
  simp only [satake_singleton₄]
  refine ⟨BaseChangeAndInduction.sat_card I.glob ρ.f ρ.2 s, fun a m => ⟨BaseChangeAndInduction.SupportCharacterSeparation.sat_ne I.glob ρ.f ρ.2 s a m, (e.1 a m).1⟩, e.2, ?_⟩
  exact d.2.trans e.2.symm
theorem tw_unit (I : AutomorphicTensorProduct.In) {η : Hecke k} (h : UH η) {ρ : CF k} (u : ρ.f.Unitary) (v : AutomorphicTensorProduct.Pl k) : (tF η ρ).f.Unitary := by
  obtain ⟨-, -, -, -, -, -, -, t, -⟩ := I.glob k _ ρ.f v ρ.2
  exact (t η).2 h u
theorem tw_ne (I : AutomorphicTensorProduct.In) {η : Hecke k} {p : AutomorphicTensorProduct.Pl k} (r : ¬ η.Unr p) {ρ ρ' : CF k} (s : (ρ.f.loc p).Sph) (s' : (ρ'.f.loc p).Sph) : tF η ρ ≠ ρ' :=
  fun e => r (TotallyRealFunctoriality.unr_of_sph I.glob ρ.f ρ.2 η s (by subst e; exact s'))
theorem sph_one (I : AutomorphicTensorProduct.In) (v : AutomorphicTensorProduct.Pl k) : ((BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k).f.loc v).Sph := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := I.glob k _ (BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k).f v (BaseChangeAndInduction.LocalBaseChange₃.trivialCuspForm k).2
  refine (h {0} ?_ ?_).1
  · have := BaseChangeAndInduction.LocalBaseChange₃.isobaricSupport_trivialCuspForm (K := k) v
    rw [isobaricSupport, Multiset.singleton_bind] at this
    rw [this, Multiset.map_singleton, BaseChangeAndInduction.nu_zero]
  · intro z hz z' hz'
    rw [Multiset.mem_singleton] at hz hz'
    subst hz hz'; norm_num
theorem eventually_tensor_satake_twist_dual (I : AutomorphicTensorProduct.In) (η : Hecke k) (ρ ρ' : CF k) (u' : ρ'.f.Unitary) : ∀ᶠ v in cofinite,
    tens (satI {tF η ρ} v) (cj (satI {dF ρ'} v)) = sc (CyclicBaseChange.A.cx η v) (tens (satI {ρ} v) (satI {ρ'} v)) := by
  filter_upwards [TotallyRealFunctoriality.eventually_satake_twist I.glob η {ρ}, loc_ev I ρ' u'] with v a b
  rw [twist_singleton] at a
  rw [a, b.2.2.2, conjMultiset_conjMultiset₂]
  exact tens_sc _ _ _
end CuspFormSystem
end CyclicBaseChange.RamanujanGL6
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.RamanujanGL6
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
namespace CuspFormSystem
variable {k : Fld} [NumberField k]
theorem sat_U (I : AutomorphicTensorProduct.In) (σ : CF k) {v : AutomorphicTensorProduct.Pl k} (s : (σ.f.loc v).Sph) (y : ℝ) (e : y = -yy σ) :
    sc ((qq k v ^ y : ℝ) : ℂ) (satI {U σ} v) = sat (σ.f.loc v) := by
  have hs : ((uu σ).loc v).Sph := CMBaseChange.sph_U s
  have q1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  rw [(BaseChangeAndInduction.UnitarityOfLifts.satake_eq_map_unitaryNormalisation I.glob I.exp σ v hs).2, satake_singleton₄, sc]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [mul_comm, e, Complex.ofReal_cpow (by linarith), Complex.ofReal_neg]
end CuspFormSystem
end CyclicBaseChange.RamanujanGL6
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange.SymSquareTwistedExteriorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U unitaryNormalisation_unitary one_lt_residueCard₁₁)
open CyclicBaseChange.TwistShiftChains (bn uOne F F_bound F_pow F_nonneg le_of_pows sum_exp_logExponents_eq multiset_eq_of_sum_exp_eq₂)
variable {k : Fld} [NumberField k]
structure GoodPlacesWithTensor (g : Isob k → AutomorphicTensorProduct.Pl k → Prop) : Prop where
  sph : ∀ {X v}, g X v → SphI X v
  loc : ∀ {X Y v}, g X v → (∀ u, g X u → SphI Y u) → g Y v
  add : ∀ {X Z v}, g X v → g Z v → g (X + Z) v
  ev : ∀ X, ∀ᶠ v in cofinite, g X v
  ten : ∀ X Z, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → ∃ B, ∀ v, g (X + Z) v → SphI B v ∧ satI B v = AutomorphicTensorProduct.tens (satI X v) (satI Z v)
variable {g : Isob k → AutomorphicTensorProduct.Pl k → Prop}
theorem GoodPlacesWithTensor.mono (t : GoodPlacesWithTensor g) {X Y v} (a : g X v) (h : ∀ u, SphI X u → SphI Y u) : g Y v := t.loc a fun u b => h u (t.sph b)
theorem tensor_sum_satake_key (I : In) (t : GoodPlacesWithTensor g) {Bf : CF k → CF k → Isob k}
    (hB : ∀ ρ τ v, g ({U ρ} + {U τ}) v → SphI (Bf ρ τ) v ∧ satI (Bf ρ τ) v = AutomorphicTensorProduct.tens (satI {U ρ} v) (satI {U τ} v))
    {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (a : g (X + Z) v) :
    SphI (bn Bf X Z) v ∧ satI (bn Bf X Z) v = AutomorphicTensorProduct.tens (satI X v) (satI Z v) := by
  have pr : ∀ ρ ∈ X, ∀ τ ∈ Z, SphI (twA (yy ρ + yy τ) (Bf ρ τ)) v ∧
      satI (twA (yy ρ + yy τ) (Bf ρ τ)) v = AutomorphicTensorProduct.tens (sat (ρ.f.loc v)) (sat (τ.f.loc v)) := fun ρ mρ τ mτ => by
    have m1 : ρ ∈ X + Z := Multiset.mem_add.2 (.inl mρ)
    have m2 : τ ∈ X + Z := Multiset.mem_add.2 (.inr mτ)
    have h := hB ρ τ v (t.mono a fun u s π m => by
        rcases Multiset.mem_add.1 m with m | m <;> rw [Multiset.mem_singleton.1 m]
        · exact CMBaseChange.sph_U (s ρ m1)
        · exact CMBaseChange.sph_U (s τ m2))
    rw [CMBaseChange.satake_singleton₃, CMBaseChange.satake_singleton₃] at h
    exact CMBaseChange.satake_normTwist_eq_tensor I (t.sph a ρ m1) (t.sph a τ m2) h.1 h.2
  refine ⟨CMBaseChange.sph_bind fun ρ mρ => CMBaseChange.sph_bind fun τ mτ => (pr ρ mρ τ mτ).1, ?_⟩
  show satI (X.bind _) v = AutomorphicTensorProduct.tens (X.bind _) (Z.bind _)
  rw [isobaricSatake_bind, CMBaseChange.tens_bind]
  refine Multiset.bind_congr fun ρ mρ => ?_
  rw [isobaricSatake_bind]
  exact Multiset.bind_congr fun τ mτ => (pr ρ mρ τ mτ).2
theorem chain (I : In) (t : GoodPlacesWithTensor g) (X : Isob k) :
    ∀ j : ℕ, ∃ P : Isob k, ∀ v, g X v → g P v ∧ satI P v = multisetTensorPow (satI X v) (j + 1) := fun j => by
  choose Bf hB using fun ρ τ : CF k => t.ten {U ρ} {U τ} (uOne ρ) (uOne τ)
  induction j with
  | zero => exact ⟨X, fun v a => ⟨a, by simp [multisetTensorPow, CMBaseChange.tens_one]⟩⟩
  | succ j ih =>
    obtain ⟨P, hv⟩ := ih
    refine ⟨bn Bf X P, fun v a => ?_⟩
    have b := t.add a (hv v a).1
    exact ⟨t.loc b fun u c => (tensor_sum_satake_key I t hB c).1, by rw [(tensor_sum_satake_key I t hB b).2, (hv v a).2]; rfl⟩
theorem F_le (I : In) (t : GoodPlacesWithTensor g) {X : Isob k} {v v' : AutomorphicTensorProduct.Pl k} (g1 : g X v) (g' : g X v') (x : ℝ) :
    F (SymplecticTransfer.qv v) x (satI X v) ≤ F (SymplecticTransfer.qv v') x (satI X v') := by
  refine le_of_pows (C := Real.exp |x|) (F_nonneg _ _ _) fun j => ?_
  obtain ⟨P, hP⟩ := chain I t X j
  obtain ⟨a, ea⟩ := hP v g1
  obtain ⟨a', ea'⟩ := hP v' g'
  have b := (F_bound I P (t.sph a) x).2
  have b' := (F_bound I P (t.sph a') x).1
  rw [ea, F_pow] at b
  rw [ea', F_pow] at b'
  have e2 : Real.exp (|x| / 2) * Real.exp (-|x| / 2) = 1 := by
    rw [← Real.exp_add, show |x| / 2 + -|x| / 2 = 0 by ring, Real.exp_zero]
  calc F (SymplecticTransfer.qv v) x (satI X v) ^ (j + 1) ≤ Real.exp (|x| / 2) * CyclicBaseChange.TwistShiftChains.G x P := b
    _ = Real.exp (|x| / 2) * (Real.exp (|x| / 2) * (Real.exp (-|x| / 2) * CyclicBaseChange.TwistShiftChains.G x P)) := by
        rw [← mul_assoc (Real.exp (|x| / 2)) (Real.exp (-|x| / 2)), e2, one_mul]
    _ ≤ Real.exp (|x| / 2) * (Real.exp (|x| / 2) * F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1)) := by gcongr
    _ = Real.exp |x| * F (SymplecticTransfer.qv v') x (satI X v') ^ (j + 1) := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
theorem exE (I : In) (t : GoodPlacesWithTensor g) {X : Isob k} (uX : AutomorphicTensorProduct.Unit X) {v v' : AutomorphicTensorProduct.Pl k} (a : g X v) (b : g X v') : lg X v = lg X v' :=
  multiset_eq_of_sum_exp_eq₂ _ _ fun x => by
    rw [sum_exp_logExponents_eq I uX (t.sph a), sum_exp_logExponents_eq I uX (t.sph b)]
    exact le_antisymm (F_le I t a b x) (F_le I t b a x)
open CyclicBaseChange.RamanujanGL6 CyclicBaseChange.RamanujanGL6.CuspFormSystem
theorem ex_ev (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) {ρ : CF k} (u : ρ.f.Unitary) {p : AutomorphicTensorProduct.Pl k} (a : g {ρ} p) :
    ∃ X : Multiset ℝ, ∀ᶠ v in cofinite, (satI {ρ} v).map (‖·‖) = X.map (qq k v ^ ·) := by
  have uX : AutomorphicTensorProduct.Unit ({ρ} : Isob k) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact u
  refine ⟨lg {ρ} p, ?_⟩
  filter_upwards [t.ev {ρ}] with v gv
  rw [← exE I t uX gv a, lg, Multiset.map_map]
  refine Multiset.map_congr rfl fun a m => ?_
  have q1 := BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ v
  rw [satake_singleton₄] at m
  have a0 := BaseChangeAndInduction.SupportCharacterSeparation.sat_ne I.glob ρ.f ρ.2 (spherical_singleton_iff₃.1 (t.sph gv)) a m
  exact (Real.rpow_logb (by linarith) (by linarith) (norm_pos_iff.2 a0)).symm
theorem goodPlace_dualForm (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) {ρ : CF k} (u : ρ.f.Unitary) {v : AutomorphicTensorProduct.Pl k} (a : g {ρ} v) : g {dF ρ} v :=
  t.mono a fun _ s => spherical_singleton_iff₃.2 (spherical_dualForm I u (spherical_singleton_iff₃.1 s))
abbrev UnitaryGoodForms (g : Isob k → AutomorphicTensorProduct.Pl k → Prop) (p : AutomorphicTensorProduct.Pl k) : Type := {ρ : CF k // ρ.f.Unitary ∧ g {ρ} p}
theorem exists_tensor_shift_bound₂ (I : AutomorphicTensorProduct.In) (t : GoodPlacesWithTensor g) (s0 : CyclicBaseChange.ExtremalShiftBound) (sh : CyclicBaseChange.Sh) {p : AutomorphicTensorProduct.Pl k} (ρ : UnitaryGoodForms g p) :
    ∃ Y : Multiset (UnitaryGoodForms g p × ℝ),
    (∀ᶠ v in cofinite, (Y.bind fun x => sc (qq k v ^ x.2 : ℝ) (satI {x.1.1} v)) = RamanujanGL6.tens (satI {ρ.1} v) (cj (satI {ρ.1} v))) ∧ ∀ f, 0 ≤ f →
      (RamanujanGL6.Bd (qq k) (satI {ρ.1}) f → ∀ x ∈ Y, |x.2| ≤ f) ∧ ∀ x ∈ Y, (∀ x' ∈ Y, x'.2 ≤ x.2) → RamanujanGL6.Bd (qq k) (satI {x.1.1}) f → x.2 ≤ f := by
  obtain ⟨r, u, gp⟩ := ρ
  have uX : AutomorphicTensorProduct.Unit ({r} : Isob k) := fun x m => by rw [Multiset.mem_singleton.1 m]; exact u
  have uZ : AutomorphicTensorProduct.Unit (dualI ({r} : Isob k)) := fun x m => by
    rw [dualI1, Multiset.mem_singleton] at m; rw [m]; exact unitary_dualForm u
  obtain ⟨B, hB⟩ := t.ten {r} (dualI {r}) uX uZ
  have key : ∀ v, g {r} v → SphI B v ∧ satI B v = RamanujanGL6.tens (satI {r} v) (satI {dF r} v) := fun v a => by
    rw [dualI1] at hB
    exact hB v (t.add a (goodPlace_dualForm I t u a))
  have gU : ∀ σ, σ ∈ B → g {U σ} p := fun σ m => t.loc gp fun w b => spherical_singleton_iff₃.2 (CMBaseChange.sph_U ((key w b).1 σ m))
  have wt : IsWeakTensorProduct₂ {r} (dualI {r}) B := by
    rw [dualI1]; exact (t.ev {r}).mono fun v a => (key v a).2
  refine ⟨B.attach.map fun σ : {x // x ∈ B} => ((⟨U σ.1, BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ.1, gU σ.1 σ.2⟩ : UnitaryGoodForms g p), -yy σ.1), ?_,
    fun f hf => ⟨fun hb x hx => ?_, fun x hx hm hb => ?_⟩⟩
  · filter_upwards [t.ev {r}, loc_ev I r u] with v a l
    rw [← l.2.2.2, ← (key v a).2, Multiset.bind_map]
    calc _ = B.attach.bind (fun σ => sat (σ.1.f.loc v)) :=
          Multiset.bind_congr fun σ _ => sat_U I σ.1 ((key v a).1 σ.1 σ.2) _ rfl
      _ = B.bind (fun σ => sat (σ.f.loc v)) := Multiset.attach_bind_coe _ (fun σ : CF k => sat (σ.f.loc v))
      _ = satI B v := rfl
  · obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hx
    show |-yy σ.1| ≤ f
    rw [abs_neg]
    exact sh k {r} (dualI {r}) B f uX uZ wt hf hb σ.1 σ.2
  · obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hx
    exact s0 k {r} (dualI {r}) B f uX uZ wt hf σ.1 σ.2
      (fun σ' m' => neg_le_neg_iff.1 (hm _ (Multiset.mem_map_of_mem _ (Multiset.mem_attach _ ⟨σ', m'⟩)))) (Or.inr (Or.inr hb))
end CyclicBaseChange.SymSquareTwistedExteriorOrders
end
end
section
open NumberField Filter
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (ofUnitaryCusp)
def TemperedAERankLeSixOrSevenWithCharacter : Prop := ∀ (K : Fld) [NumberField K], SolubleTowers.Adm K → ∀ π : UC K, π.1.1 ≤ 6 ∨ (π.1.1 = 7 ∧ ∃ χ : UC K, χ.1.1 = 1 ∧
  ∀ᶠ v in cofinite, ∃ c, satI {ofUnitaryCusp χ} v = {c} ∧ (satI {ofUnitaryCusp π} v).map (fun z => c * z⁻¹) = satI {ofUnitaryCusp π} v) → TotallyRealAndCMFunctoriality.Tempered π
end CyclicBaseChange
end
end
