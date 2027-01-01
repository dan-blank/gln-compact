import Mathlib
import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiProductHolomorphy
import Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange
import Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.Basic
import Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicExtensionCharacter
section
open Topology
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
def HasNonvanishingEntireExtension (P a : ℂ → ℂ) : Prop := ∃ (Φ : ℂ → ℂ) (x : ℝ), Differentiable ℂ Φ ∧ (∀ s : ℂ, 1 ≤ s.re → Φ s ≠ 0) ∧
  ∀ z : ℂ, x < z.re → Φ z = P z * a z
theorem idt {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ) (h : ∀ s : ℂ, x₀ < s.re → f s = g s) : f = g := by
  have o : {s : ℂ | x₀ < s.re} ∈ 𝓝 ((x₀ + 1 : ℝ) : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z)
    (Filter.eventually_of_mem o fun s hs => h s hs)
theorem sp {f a : ℂ → ℂ} {c : ℂ} {x : ℝ} (hf : Differentiable ℂ f) (h : ∀ z : ℂ, x < z.re → f z = (z - c) * a z) (h0 : f c = 0) :
    ∃ (Φ : ℂ → ℂ) (y : ℝ), Differentiable ℂ Φ ∧ ∀ z : ℂ, y < z.re → Φ z = a z := by
  refine ⟨dslope f c, max x c.re, ?_, fun z hz => ?_⟩
  · have := (Complex.differentiableOn_dslope (s := Set.univ) (f := f) (c := c) Filter.univ_mem).2 hf.differentiableOn
    exact differentiableOn_univ.1 this
  · have hx : x < z.re := lt_of_le_of_lt (le_max_left _ _) hz
    have hc : c.re < z.re := lt_of_le_of_lt (le_max_right _ _) hz
    have ne : z ≠ c := fun e => by rw [e] at hc; exact lt_irrefl _ hc
    have ne' : z - c ≠ 0 := sub_ne_zero.2 ne
    rw [dslope_of_ne _ ne, slope_def_field, h0, sub_zero, h z hx]
    field_simp
theorem nz_l {p q L : ℂ → ℂ} (e : ∀ s, L s = p s * q s) {s : ℂ} (h : L s ≠ 0) : p s ≠ 0 := fun c => h (by rw [e, c, zero_mul])
theorem nz_r {p q L : ℂ → ℂ} (e : ∀ s, L s = p s * q s) {s : ℂ} (h : L s ≠ 0) : q s ≠ 0 := fun c => h (by rw [e, c, mul_zero])
theorem core_none {f g a b L : ℂ → ℂ} {c₁ c₂ : ℂ} {x : ℝ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : ∀ z : ℂ, x < z.re → f z = (z - c₁) * a z) (hb : ∀ z : ℂ, x < z.re → g z = (z - c₂) * b z)
    (hL : Differentiable ℂ L) (hL0 : ∀ s : ℂ, 1 ≤ s.re → L s ≠ 0) (hab : ∀ z : ℂ, x < z.re → L z = a z * b z)
    (n1 : f c₁ = 0) (n2 : g c₂ = 0) : HasNonvanishingEntireExtension 1 a ∧ HasNonvanishingEntireExtension 1 b := by
  obtain ⟨Φ, y, dΦ, eΦ⟩ := sp hf ha n1
  obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb n2
  have e : L = fun s => Φ s * Ψ s := idt hL (dΦ.mul dΨ) (max x (max y y')) fun s hs => by
    have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
    have h2 : max y y' < s.re := lt_of_le_of_lt (le_max_right _ _) hs
    rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_left _ _) h2), eΨ s (lt_of_le_of_lt (le_max_right _ _) h2)]
  have e' : ∀ s, L s = Φ s * Ψ s := fun s => congrFun e s
  exact ⟨⟨Φ, y, dΦ, fun s hs => nz_l e' (hL0 s hs), fun z hz => by simp [eΦ z hz]⟩,
    ⟨Ψ, y', dΨ, fun s hs => nz_r e' (hL0 s hs), fun z hz => by simp [eΨ z hz]⟩⟩
theorem core_pole {f g a b F : ℂ → ℂ} {c₁ c₂ c : ℂ} {x : ℝ} (hc : 1 ≤ c.re) (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ha : ∀ z : ℂ, x < z.re → f z = (z - c₁) * a z) (hb : ∀ z : ℂ, x < z.re → g z = (z - c₂) * b z)
    (hF : Differentiable ℂ F) (hF0 : ∀ s : ℂ, 1 ≤ s.re → F s ≠ 0) (hab : ∀ z : ℂ, x < z.re → F z = (z - c) * (a z * b z))
    (n1 : f c₁ ≠ 0 → c₁ = c) (n2 : g c₂ ≠ 0 → c₂ = c) :
    (HasNonvanishingEntireExtension (fun s => s - c) a ∧ HasNonvanishingEntireExtension 1 b) ∨ (HasNonvanishingEntireExtension 1 a ∧ HasNonvanishingEntireExtension (fun s => s - c) b) := by
  have dl : Differentiable ℂ fun s : ℂ => s - c := by fun_prop
  by_cases u : f c₁ = 0
  · obtain ⟨Φ, y, dΦ, eΦ⟩ := sp hf ha u
    by_cases v : g c₂ = 0
    · exfalso
      obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb v
      have e : F = fun s => (s - c) * (Φ s * Ψ s) := idt hF (dl.mul (dΦ.mul dΨ)) (max x (max y y')) fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        have h2 : max y y' < s.re := lt_of_le_of_lt (le_max_right _ _) hs
        rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_left _ _) h2), eΨ s (lt_of_le_of_lt (le_max_right _ _) h2)]
      exact hF0 c hc (by rw [e]; simp)
    · right
      have cc := n2 v
      subst cc
      have e : F = fun s => Φ s * g s := idt hF (dΦ.mul hg) (max x y) fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        rw [hab s h1, eΦ s (lt_of_le_of_lt (le_max_right _ _) hs), hb s h1]; ring
      have e' : ∀ s, F s = Φ s * g s := fun s => congrFun e s
      exact ⟨⟨Φ, y, dΦ, fun s hs => nz_l e' (hF0 s hs), fun z hz => by simp [eΦ z hz]⟩,
        ⟨g, x, hg, fun s hs => nz_r e' (hF0 s hs), hb⟩⟩
  · have cc := n1 u
    subst cc
    by_cases v : g c₂ = 0
    · left
      obtain ⟨Ψ, y', dΨ, eΨ⟩ := sp hg hb v
      have e : F = fun s => f s * Ψ s := idt hF (hf.mul dΨ) (max x y') fun s hs => by
        have h1 : x < s.re := lt_of_le_of_lt (le_max_left _ _) hs
        rw [hab s h1, eΨ s (lt_of_le_of_lt (le_max_right _ _) hs), ha s h1]; ring
      have e' : ∀ s, F s = f s * Ψ s := fun s => congrFun e s
      exact ⟨⟨f, x, hf, fun s hs => nz_l e' (hF0 s hs), ha⟩,
        ⟨Ψ, y', dΨ, fun s hs => nz_r e' (hF0 s hs), fun z hz => by simp [eΨ z hz]⟩⟩
    · exfalso
      have cc := n2 v
      subst cc
      have e : (fun s => f s * g s) = fun s => (s - c₂) * F s := idt (hf.mul hg) (dl.mul hF) x fun s hs => by
        rw [ha s hs, hb s hs, hab s hs]; ring
      have := congrFun e c₂
      simp only [sub_self, zero_mul] at this
      exact (mul_ne_zero u v) this
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CMBaseChange (aE asaiFactor_split asaiFactor_of_unique_place asaiEuler_eq_asaiFactor_satake IsSplitOrInertPlace eventually_goodPlace_quadratic tau tens_smul eval_asaiPolynomial_map_mul eval_eulerPolynomial_map_mul asaiPolynomial_def e2 e2_cons e2_zero tens_cons eulerPolynomial_add_eq_mul asP)
open BaseChangeAndInduction.UnitarityOfLifts (one_lt_residueCard₁₁ cpow_pow residueCard_eq_pow_inertiaDeg₂ place_cases)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
abbrev CuspFormTwist (ρ : CF k') (g : Hecke k') : CF k' := cf (ρ.f.tw g) ρ.2
theorem isobaricSatake_singleton₄ (ρ : CF k') (w : AutomorphicTensorProduct.Pl k') : satI {ρ} w = sat (ρ.f.loc w) := by simp [satI]
theorem sat_tw_ae (hG : Glob) (ρ : CF k') (g : Hecke k') :
    ∀ᶠ w in cofinite, sat ((CuspFormTwist ρ g).f.loc w) = (sat (ρ.f.loc w)).map (cx g w * ·) := by
  filter_upwards [UnitarityOfLifts.glob_sph hG ρ, UnitarityOfLifts.glob_sph hG (CuspFormTwist ρ g)] with w a b
  rw [show (CuspFormTwist ρ g).f = ρ.f.tw g from rfl, SupportCharacterSeparation.sat_tw hG ρ.f ρ.2 g a b]
  exact Multiset.map_congr rfl fun x _ => mul_comm _ _
theorem heckeUniformizerValue_ne_zero (g : Hecke k') (w : AutomorphicTensorProduct.Pl k') : cx g w ≠ 0 := Units.ne_zero _
theorem gp2 (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ v in cofinite,
    (∃ w₁ w₂, w₁ ≠ w₂ ∧ ov C.le v = {w₁, w₂} ∧ fd C.le w₁ = 1 ∧ fd C.le w₂ = 1 ∧ tau σ w₁ = w₂ ∧ tau σ w₂ = w₁ ∧ cx η v = 1) ∨
    (∃ w, ov C.le v = {w} ∧ fd C.le w = 2 ∧ tau σ w = w ∧ cx η v = -1) := by
  filter_upwards [eventually_goodPlace_quadratic hPl C, LocalCoefficients.BaseChangeRankOne.unr_ae η] with v g hur
  rcases place_cases hPl C Nat.prime_two v hur with ⟨-, h1, hc, -⟩ | ⟨w, hw, -, hp⟩
  · rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w, e, -, -⟩
    · exact Or.inl ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩
    · rw [e] at hc; simp at hc
  · rcases g with ⟨w₁, w₂, ne, e, -⟩ | ⟨w', e, f, t⟩
    · exfalso
      rw [hw] at e
      have a1 : w₁ ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e]; simp
      have a2 : w₂ ∈ ({w} : Finset (AutomorphicTensorProduct.Pl k')) := by rw [e]; simp
      simp only [Finset.mem_singleton] at a1 a2
      exact ne (a1.trans a2.symm)
    · exact Or.inr ⟨w', e, f, t, hp.eq_neg_one_of_two_right⟩
theorem eval_tw (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    evq v (CMBaseChange.asE C.le {CuspFormTwist ρ g} v) z = (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  filter_upwards [eventually_goodPlace_quadratic hPl C, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le (sat_tw_ae hG ρ g), hc] with v gp hs hc z
  rw [asaiEuler_eq_asaiFactor_satake, asaiEuler_eq_asaiFactor_satake, evq]
  rcases gp with ⟨w₁, w₂, ne, e, -⟩ | ⟨w, e, -⟩
  · have m1 : w₁ ∈ ov C.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C.le v := by rw [e]; simp
    rw [e, Finset.prod_pair ne] at hc
    rw [asaiFactor_split _ _ _ ne e, asaiFactor_split _ _ _ ne e]
    simp only [isobaricSatake_singleton₄]
    rw [hs w₁ m1, hs w₂ m2, tens_smul, eval_eulerPolynomial_map_mul, hc]
  · have m1 : w ∈ ov C.le v := by rw [e]; simp
    rw [e, Finset.prod_singleton] at hc
    rw [asaiFactor_of_unique_place _ _ _ e, asaiFactor_of_unique_place _ _ _ e]
    simp only [isobaricSatake_singleton₄]
    rw [hs w m1, eval_asaiPolynomial_map_mul, hc]
theorem tens_sq (T : Multiset ℂ) : tens T T = T.map (· ^ 2) + e2 T + e2 T := by
  induction T using Multiset.induction_on with
  | empty => simp [tens, e2_zero]
  | cons a T ih =>
    rw [tens_cons, AutomorphicTensorProduct.b7_tens_comm T, tens_cons, ih, e2_cons, Multiset.map_cons, Multiset.map_cons, pow_two,
      ← Multiset.singleton_add, ← Multiset.singleton_add]
    abel
theorem eul_neg (T : Multiset ℂ) (y : ℂ) : (eulerPolynomial₂ T).eval y * (eulerPolynomial₂ T).eval (-y) = (eulerPolynomial₂ (T.map (· ^ 2))).eval (y ^ 2) := by
  induction T using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a T ih =>
    rw [Multiset.map_cons]
    simp only [eulerPolynomial₂, Multiset.map_cons, Multiset.prod_cons, eval_mul] at ih ⊢
    rw [← ih]
    simp
    ring
theorem asaiPoly_eval_mul_eval_neg (T : Multiset ℂ) (y : ℂ) : (asP T).eval y * (asP T).eval (-y) = (eulerPolynomial₂ (tens T T)).eval (y ^ 2) := by
  rw [tens_sq, eulerPolynomial_add_eq_mul, eulerPolynomial_add_eq_mul, asaiPolynomial_def, eval_mul, eval_mul, eval_mul, eval_mul, expand_eval, expand_eval, neg_sq, ← eul_neg]
  ring
theorem asai_mul_twisted_asai_eq_prod_rankinSelberg (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    (CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) * (CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) =
      ∏ w ∈ ov C.le v, (eulerPolynomial₂ (tens (sat ((CuspFormTwist ρ g).f.loc w)) (sat ((CuspFormTwist ρ g).f.loc (tau σ w))))).eval ((SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
  filter_upwards [gp2 hPl C, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le (sat_tw_ae hG ρ g), hc] with v gp hs hc z
  have q0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith [one_lt_residueCard₁₁ v]
  rw [asaiEuler_eq_asaiFactor_satake]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩ | ⟨w, e, f, t, h1⟩
  · have m1 : w₁ ∈ ov C.le v := by rw [e]; simp
    have m2 : w₂ ∈ ov C.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
    have u2 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m2
    have e1 : SymplecticTransfer.qv w₁ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w₁, u1, f1, pow_one]
    have e2' : SymplecticTransfer.qv w₂ = SymplecticTransfer.qv v := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w₂, u2, f2, pow_one]
    rw [e, Finset.prod_pair ne] at hc
    rw [e, Finset.prod_pair ne, t1, t2, hs w₁ m1, hs w₂ m2, tens_smul, tens_smul, eval_eulerPolynomial_map_mul, eval_eulerPolynomial_map_mul, e1, e2',
      asaiFactor_split _ _ _ ne e, h1, mul_one, mul_comm (cx g w₂), hc, AutomorphicTensorProduct.b7_tens_comm (sat (ρ.f.loc w₂))]
    simp only [isobaricSatake_singleton₄]
  · have m1 : w ∈ ov C.le v := by rw [e]; simp
    have u1 := BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 m1
    have e1 : SymplecticTransfer.qv w = SymplecticTransfer.qv v ^ 2 := by rw [residueCard_eq_pow_inertiaDeg₂ C.le w, u1, f]
    rw [e, Finset.prod_singleton] at hc
    rw [e, Finset.prod_singleton, t, hs w m1, tens_smul, eval_eulerPolynomial_map_mul, asaiFactor_of_unique_place _ _ _ e, h1, e1,
      show (((SymplecticTransfer.qv v ^ 2 : ℝ)) : ℂ) ^ (-z) = ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ 2 from cpow_pow _ q0 2 z, hc]
    simp only [isobaricSatake_singleton₄]
    rw [show c v * -1 * (SymplecticTransfer.qv v : ℂ) ^ (-z) = -(c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)) by ring, asaiPoly_eval_mul_eval_neg]
    congr 1
    ring
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A.AsaiOrderAnalysis
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open CMBaseChange (eventually_goodPlace_quadratic)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def E (G : AutomorphicTensorProduct.Pl k' → Prop) (σ : k' ≃+* k') (ρ₁ : CF k') (t : ℝ) : Prop := ∀ᶠ w in cofinite, G w →
  (sat (ρ₁.f.loc (CMBaseChange.tau σ w))).map (((SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I))) * ·) = (sat (ρ₁.f.loc w)).map (·⁻¹)
theorem q_ne (w : AutomorphicTensorProduct.Pl k') (t : ℝ) : (SymplecticTransfer.qv w : ℂ) ^ ((t : ℂ) * Complex.I) ≠ 0 := by
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
  rw [Complex.cpow_def_of_ne_zero q0]
  exact Complex.exp_ne_zero _
theorem map_inj {u : ℂ} (hu : u ≠ 0) {X Y : Multiset ℂ} : X = Y ↔ X.map (u * ·) = Y.map (u * ·) :=
  ⟨fun e => by rw [e], fun e => Multiset.map_injective (mul_right_injective₀ hu) e⟩
theorem ms1 (A B : Multiset ℂ) {r : ℂ} (hr : r ≠ 0) : A.map (r⁻¹ * ·) = B.map (·⁻¹) ↔ A = B.map fun x => r * x⁻¹ := by
  rw [map_inj hr, Multiset.map_map, Multiset.map_map]
  have e : ((r * ·) ∘ (r⁻¹ * ·) : ℂ → ℂ) = id := by funext x; simp [hr]
  rw [e, Multiset.map_id]
  rfl
theorem ms2 (A B : Multiset ℂ) (a : ℂ) {b r : ℂ} (hb : b ≠ 0) (hr : r ≠ 0) :
    (A.map (a * ·)).map (r⁻¹ * ·) = (B.map (b * ·)).map (·⁻¹) ↔ A.map ((a * b) * ·) = B.map fun x => r * x⁻¹ := by
  rw [map_inj (mul_ne_zero hr hb), Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map]
  have e1 : ((r * b * ·) ∘ (r⁻¹ * ·) ∘ (a * ·) : ℂ → ℂ) = ((a * b) * ·) := by
    funext x; simp only [Function.comp]; field_simp
  have e2 : ((r * b * ·) ∘ (·⁻¹) ∘ (b * ·) : ℂ → ℂ) = fun x => r * x⁻¹ := by
    funext x; simp only [Function.comp, mul_inv]; field_simp
  simp only [Function.comp_assoc] at e1 e2 ⊢
  rw [e1, e2]
theorem E_one (h : k ≤ k') (G : AutomorphicTensorProduct.Pl k' → Prop) (ρ₁ : CF k') (t : ℝ) : E G σ ρ₁ t ↔ IsConjugateSelfDualTwist₂ G h σ ρ₁ (fun _ => 1) t := by
  unfold E IsConjugateSelfDualTwist₂
  refine Filter.eventually_congr (Eventually.of_forall fun w => imp_congr_right fun _ => ?_)
  rw [Complex.cpow_neg, ms1 _ _ (q_ne w t), isobaricSatake_singleton₄, isobaricSatake_singleton₄]
  simp
theorem tt (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) : ∀ᶠ w in cofinite, CMBaseChange.tau σ (CMBaseChange.tau σ w) = w :=
  (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 (by filter_upwards [eventually_goodPlace_quadratic hPl C] with v g w hw using (CMBaseChange.tau_tau g hw).2)
theorem at_tau (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) {Q : AutomorphicTensorProduct.Pl k' → Prop} (h : ∀ᶠ w in cofinite, Q w) :
    ∀ᶠ w in cofinite, Q (CMBaseChange.tau σ w) := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [(BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).1 h, eventually_goodPlace_quadratic hPl C] with v a g w hw using a _ (CMBaseChange.tau_tau g hw).1
theorem E_tw (hG : Glob) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ w in cofinite, cx g (CMBaseChange.tau σ w) * cx g w = c (und C.le w) ^ fd C.le w) (G : AutomorphicTensorProduct.Pl k' → Prop) (t : ℝ) :
    E G σ (CuspFormTwist ρ g) t ↔ IsConjugateSelfDualTwist₂ G C.le σ ρ c t := by
  unfold E IsConjugateSelfDualTwist₂
  refine Filter.eventually_congr ?_
  filter_upwards [sat_tw_ae hG ρ g, at_tau hPl C (sat_tw_ae hG ρ g), hc] with w a b d
  refine imp_congr_right fun _ => ?_
  rw [a, b, isobaricSatake_singleton₄, isobaricSatake_singleton₄, Complex.cpow_neg, ms2 _ _ _ (heckeUniformizerValue_ne_zero g w) (q_ne w t), d]
theorem eventually_cx_tau_mul_cx (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (g : Hecke k') (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) :
    ∀ᶠ w in cofinite, cx g (CMBaseChange.tau σ w) * cx g w = c (und C.le w) ^ fd C.le w := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [eventually_goodPlace_quadratic hPl C, hc] with v gp hc w hw
  rw [BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w', e, f, t⟩
  · rw [e, Finset.prod_pair ne] at hc
    rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [t1, f1, pow_one, mul_comm, hc]
    · rw [t2, f2, pow_one, hc]
  · rw [e, Finset.prod_singleton] at hc
    rw [e, Finset.mem_singleton] at hw
    subst hw
    rw [t, f, hc, pow_two]
theorem split_fd (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) :
    ∀ᶠ w in cofinite, CMBaseChange.tau σ w ≠ w → fd C.le w = 1 ∧ cx η (und C.le w) = 1 := by
  refine (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := C.le)).2 ?_
  filter_upwards [gp2 hPl C] with v gp w hw n
  rw [BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.1 hw]
  rcases gp with ⟨w₁, w₂, ne, e, f1, f2, t1, t2, h1⟩ | ⟨w', e, f, t, h1⟩
  · rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact ⟨f1, h1⟩
    · exact ⟨f2, h1⟩
  · rw [e, Finset.mem_singleton] at hw
    subst hw
    exact absurd t n
theorem isConjugateSelfDualTwist_of_mul_quadraticChar (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (t : ℝ)
    (h : IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ (fun v => c v * cx η v) t) : IsConjugateSelfDualTwist₂ (fun w => CMBaseChange.tau σ w ≠ w) C.le σ ρ c t := by
  unfold IsConjugateSelfDualTwist₂ at h ⊢
  filter_upwards [h, split_fd hPl C] with w a b n
  obtain ⟨f, e⟩ := b n
  have := a n
  simp only [f, pow_one, e, mul_one] at this ⊢
  exact this
theorem sat_c (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) :
    ∀ᶠ w in cofinite, ((ρ₁.f.cj σ).loc w).Sph ∧ sat ((ρ₁.f.cj σ).loc w) = sat (ρ₁.f.loc (CMBaseChange.tau σ w)) := by
  filter_upwards [tt hPl C, at_tau hPl C (UnitarityOfLifts.glob_sph I.glob ρ₁)] with w a b
  have c := BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below I.glob I.exp ρ₁.f ρ₁.2 u σ (CMBaseChange.tau σ w) b
  rw [show below σ.toRingHom (CMBaseChange.tau σ w) = w from a] at c
  exact c
theorem sides (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ) :
    ∀ᶠ w in cofinite, sat (((ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I)).loc w) =
      (sat (ρ₁.f.loc (CMBaseChange.tau σ w))).map (((SymplecticTransfer.qv w : ℂ) ^ (-((t : ℂ) * Complex.I))) * ·) ∧
      sat (ρ₁.f.dual.loc w) = (sat (ρ₁.f.loc w)).map (·⁻¹) := by
  filter_upwards [UnitarityOfLifts.glob_sph I.glob ρ₁, sat_c I hPl C ρ₁ u] with w c d
  refine ⟨?_, (AutomorphicTensorProduct.sat_dual I.glob I.exp ρ₁.2 u c).2⟩
  rw [AutomorphicTensorProduct.sat_twAbs I ρ₁.2 _ d.1 (AutomorphicTensorProduct.Sl.sph_abs _ d.1), d.2]
theorem satake_relation_of_dual_conj (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ₁ : CF k') (u : ρ₁.f.Unitary) (t : ℝ) (G : AutomorphicTensorProduct.Pl k' → Prop)
    (d : RankinSelbergTheory.Du ρ₁.f (ρ₁.f.cj σ) t) : E G σ ρ₁ t := by
  obtain ⟨h, e⟩ := d
  have e' : (ρ₁.f.cj σ).twAbs ((t : ℂ) * Complex.I) = ρ₁.f.dual := e
  unfold E
  filter_upwards [sides I hPl C ρ₁ u t] with w a _
  rw [← a.1, ← a.2, e']
theorem dual_twist_parameter_unique (hP : RankinSelbergTheory.Part) {n m : ℕ} (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (S) (α β) (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) (a : RankinSelbergTheory.Sat π S α) (b : RankinSelbergTheory.Sat π' S β) {t t' : ℝ} (d : RankinSelbergTheory.Du π π' t) (d' : RankinSelbergTheory.Du π π' t') : t = t' := by
  have P := hP k n m π π' S α β hn hm u u' a b
  obtain ⟨f, L, hf, -, hL, hf0, e⟩ := P.2 t d
  obtain ⟨f', L', hf', -, hL', -, e'⟩ := P.2 t' d'
  have id := idt (f := fun s => f s * (s - 1 - t' * Complex.I)) (g := fun s => f' s * (s - 1 - t * Complex.I))
    (hf.mul (by fun_prop)) (hf'.mul (by fun_prop)) 1 fun s hs => by
      have : L s = L' s := (hL s hs).unique (hL' s hs)
      rw [e s hs, e' s hs, this]; ring
  have h1 := congrFun id (1 + t * Complex.I)
  have z1 : (1 + (t : ℂ) * Complex.I) - 1 - t * Complex.I = 0 := by ring
  simp only [z1, mul_zero] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_left (hf0 _ (by simp))
  have h3 : ((t : ℂ) - t') * Complex.I = 0 := by linear_combination h2
  have h4 := (mul_eq_zero.1 h3).resolve_right Complex.I_ne_zero
  exact_mod_cast sub_eq_zero.1 h4
theorem eulerFactor_eq_asai_mul_twisted_asai (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (ρ : CF k') (g : Hecke k') (u : (CuspFormTwist ρ g).f.Unitary) (c : AutomorphicTensorProduct.Pl k → ℂ)
    (hc : ∀ᶠ v in cofinite, ∏ w ∈ ov C.le v, cx g w = c v) : ∀ᶠ v in cofinite, ∀ z : ℂ,
    ∏ w ∈ ov C.le v, (RankinSelbergTheory.eul (UnitarityOfLifts.sa I.glob (CuspFormTwist ρ g) w) (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) ((SymplecticTransfer.qv w : ℂ) ^ (-z)))⁻¹ =
    ((CMBaseChange.asE C.le {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ * ((CMBaseChange.asE C.le {ρ} v).eval (c v * cx η v * (SymplecticTransfer.qv v : ℂ) ^ (-z)))⁻¹ := by
  filter_upwards [asai_mul_twisted_asai_eq_prod_rankinSelberg I.glob hPl C ρ g c hc, BaseChangeAndInduction.UnitarityOfLifts.eventually_forall_placesOver₂ C.le ((UnitarityOfLifts.glob_sph I.glob (CuspFormTwist ρ g)).and (sat_c I hPl C (CuspFormTwist ρ g) u))] with v a b z
  rw [← mul_inv, a z, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨s1, s2, s3⟩ := b w hw
  have e1 : sat (((CuspFormTwist ρ g).f.cj σ).loc w) = ms (UnitarityOfLifts.sa I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w) := (UnitarityOfLifts.sa_spec I.glob (cf ((CuspFormTwist ρ g).f.cj σ) ρ.2) w s2).2
  rw [← s3, (UnitarityOfLifts.sa_spec I.glob (CuspFormTwist ρ g) w s1).2, e1, UnitarityOfLifts.eval_tens]
end CyclicBaseChange.A.AsaiOrderAnalysis
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace CyclicBaseChange.A
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AsaiOrderAnalysis
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
namespace AsaiOrderAnalysis
def PartialAsaiProduct (h : k ≤ k') (ρ : CF k') (c : AutomorphicTensorProduct.Pl k → ℂ) (S : Finset (AutomorphicTensorProduct.Pl k)) (z : ℂ) : ℂ :=
  ∏' v : {v // v ∉ S}, ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹
theorem asaiL_of_hasProd {h : k ≤ k'} {ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {S : Finset (AutomorphicTensorProduct.Pl k)} {P : ℂ → ℂ} {X : ℝ}
    (H : HasNonvanishingEntireExtension P (PartialAsaiProduct h ρ c S))
    (p : ∀ z : ℂ, X < z.re → HasProd (fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) (PartialAsaiProduct h ρ c S z)) :
    AsL h ρ c S P := by
  obtain ⟨Φ, x, d, n, e⟩ := H
  exact ⟨Φ, max x X, d, n, fun z hz => ⟨PartialAsaiProduct h ρ c S z, p z (lt_of_le_of_lt (le_max_right _ _) hz), e z (lt_of_le_of_lt (le_max_left _ _) hz)⟩⟩
theorem pa {h : k ≤ k'} {ρ₁ ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {S : Finset (AutomorphicTensorProduct.Pl k)} {f : ℂ → ℂ} {x t : ℝ}
    (p : ∀ z : ℂ, x < z.re → ∃ a, HasProd (fun v : {v // v ∉ S} => (evq v.1 (CMBaseChange.asE h {ρ₁} v.1) z)⁻¹) a ∧ f z = (z - 1 - t * Complex.I) * a)
    (e : ∀ v ∉ S, ∀ z : ℂ, evq v (CMBaseChange.asE h {ρ₁} v) z = (CMBaseChange.asE h {ρ} v).eval (c v * (SymplecticTransfer.qv v : ℂ) ^ (-z))) (z : ℂ) (hz : x < z.re) :
    HasProd (fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹) (PartialAsaiProduct h ρ c S z) ∧
      f z = (z - (1 + t * Complex.I)) * PartialAsaiProduct h ρ c S z := by
  obtain ⟨α, hα, e2⟩ := p z hz
  have e3 : (fun v : {v // v ∉ S} => (evq v.1 (CMBaseChange.asE h {ρ₁} v.1) z)⁻¹) =
      fun v : {v // v ∉ S} => ((CMBaseChange.asE h {ρ} v.1).eval (c v.1 * (SymplecticTransfer.qv v.1 : ℂ) ^ (-z)))⁻¹ := funext fun v => by rw [e v.1 v.2 z]
  rw [e3] at hα
  have e4 : PartialAsaiProduct h ρ c S z = α := hα.tprod_eq
  rw [e4, e2]
  exact ⟨hα, by ring⟩
theorem isConjugateSelfDualTwist_of_all_places {h : k ≤ k'} {G : AutomorphicTensorProduct.Pl k' → Prop} {ρ : CF k'} {c : AutomorphicTensorProduct.Pl k → ℂ} {t : ℝ}
    (H : IsConjugateSelfDualTwist₂ (fun _ => True) h σ ρ c t) : IsConjugateSelfDualTwist₂ G h σ ρ c t := by
  unfold IsConjugateSelfDualTwist₂ at H ⊢
  filter_upwards [H] with w a _ using a trivial
end AsaiOrderAnalysis
end CyclicBaseChange.A
end
end
