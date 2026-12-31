module

public import AbcConjecture.Foundations.JetTheory.Lifts.CutAtOnePrime
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.RandomTranslates
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.ShiftedFiber
import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity.UniformShifts
import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.LengthPreservingMaps
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ}

abbrev Fam (A : Arith) (n C₀ : ℕ) (s : Sc) := ∀ p : PrimeWindow₂ C₀ s.J, Site (p := p.1) (A.res p.1) n s.lam s.eta
def IsLift {s : Sc} (𝒮 : Fam A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PrimeWindow₂ C₀ s.J, (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : NameSampleSpace → ℤ) : Prop :=
  Most ς fun p => ∀ E, Hat s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).inc (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {Wb : ResData p} {lam η : ℝ} (S : Site Wb n lam η)
theorem Site.inc_dist (x y : S.W.M.F) : dist (S.inc x) (S.inc y) = dist x y :=
  (FiniteLengthSystem.isometry_mapFiltration₂ S.φ S.lg).dist_eq x y
theorem Site.inc_box (x y : S.W.M.F) : S.inc (x ⊞₂ y) = S.inc x ⊞₂ S.inc y := FiniteLengthSystem.mapFiltration_box S.φ S.lg x y
theorem Site.inc_smul (c : ℝ≥0) (x : S.W.M.F) : S.inc (c • x) = c • S.inc x :=
  Fil.mapVal_smul _ S.lg (S.φ.app Unit).map_top' c x
theorem Site.inc_act (g : Ren) (x : S.W.M.F) : S.inc (g • x) = g • S.inc x := S.inc_g g x
theorem Site.inclusion_clip₂ (a : ℝ≥0) (x : S.W.M.F) : S.inc (x.clip a) = (S.inc x).clip a :=
  Fil.mapVal_clip_comm _ S.lg (S.φ.app Unit).map_top' a x
theorem Site.inc_mean (x : S.W.M.F) : (S.inc x).mean = x.mean ∧ nrm (S.inc x) = nrm x :=
  ⟨FiniteLengthSystem.mean_mapFiltration₃ S.φ S.lg x, (Fil.inner_le_mapVal _ S.lg (S.φ.app Unit).map_top' x x).2⟩
theorem Site.inc_zero : S.inc 0 = 0 := FiniteLengthSystem.mapFiltration_zero₂ S.φ S.lg
theorem Site.inclusion_varFiltration {Γ : Type} {Z : NameSampleSpace → Γ} (h : Loc Z) : S.inc (FZ S.W Z) = FZ Wb Z := S.inc_F _ (plus_F h)
theorem Site.inclusion_negCoordinateFiltration (I : Finset Name) : S.inc (negCoordinateFiltration S.W I) = negCoordinateFiltration Wb I := S.inc_F _ ⟨I, LeveledPartitionParty.isOn_variablePartition le_top⟩
theorem Site.inc_proj (Γ : Subgroup Ren) [Finite Γ] (x : S.W.M.F) :
    S.inc (Hadamard.proj {y | ∀ g ∈ Γ, g • y = y} x) = Hadamard.proj {y | ∀ g ∈ Γ, g • y = y} (S.inc x) := by
  have := Fintype.ofFinite Γ
  have fixed : ∀ {X : Type} [MulAction Ren X], {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    Set.ext fun _ => ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g => isometry_smul _ g.1⟩
  have : IsIsometricSMul Γ Wb.M.F := ⟨fun g => isometry_smul _ g.1⟩
  rw [fixed, fixed, ← Hadamard.bary_orbit, ← Hadamard.bary_orbit]
  refine (Hadamard.map_bary _ _ _ (fun _ _ => by positivity) (by simp) (FiniteLengthSystem.isometry_mapFiltration₂ S.φ S.lg)).trans ?_
  congr 1
  exact funext fun g : Γ => S.inc_g g.1 x
theorem Site.inclusion_integerNodeFiber {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.inc (hZ p c z s) = hZ p c (fun v => S.inc (z v)) s :=
  (integerNodeFiber_hom p hc S.φ S.lg z s).symm
end Inc

namespace IsLift
variable {s : Sc} {𝒮 : Fam A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeWindow₂ C₀ s.J, (NameSampleSpace → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : NameSampleSpace → ℤ}
theorem mono (h : IsLift 𝒮 ς e y x V) {ς' e' : ℝ} (hς : ς ≤ ς') (he : e ≤ e') : IsLift 𝒮 ς' e' y x V :=
  Most.mono h hς fun _ H E hE => (H E hE).trans he
theorem g (h : IsLift 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : Ren) :
    IsLift 𝒮 ς e (g • y) x (variableMap₂ g V) := Most.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : NameSampleSpace → Γ), variableMap₂ g⁻¹ (variableMap₂ g Z) = Z ∧ variableMap₂ g (variableMap₂ g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.variableMap₆ (hV.variableMap₅ g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, Site.inc_act, reduction_smul, _root_.dist_smul]
  exact H _ hat
end IsLift
variable (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem op_proj (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) {Γ : Type} (Z : NameSampleSpace → Γ) (v : A.M.F)
    (R B : ℝ) (vo : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (prZ Z v) ≤ s.ti c ∧ Most (s.ti c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).inc (prZ Z (vo p))) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p)) + s.ti c := by
  obtain ⟨C', hC'⟩ := Lift.op_mean hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_mul_pow_mul_tinyError_le 3 0 c, ev_lam_ge 1, eventually_error_pos_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B vo hZ hv hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have τ0 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.ev_stabOn hZ v τ0).and
    (eventually_all.2 fun p => Lift.ev_stabOn hZ (vo p) τ0)).exists
  have := Lift.finite_stabOn Z I
  obtain ⟨w, hw, near, nearP⟩ := mean (Lift.stabOn Z I) v R B hv (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add near hI).trans (by linarith)),
    nearP.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.lipschitz_dist_subgroupProj_le (Lift.stabOn Z I) (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p))
  have h₃ := hIP p
  rw [← Site.inc_dist, Site.inc_proj] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem cop (c : ℕ) : ∀ᶠ s : Sc in adm, ∀ (𝒮 : Fam A n C₀ s) (v : A.M.F) (R B : ℝ) (vo : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → Most (s.ti c) fun p =>
      nrm (pr0 (vo p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).inc (vo p)) + s.ti c := by
  obtain ⟨C', hC'⟩ := op_proj (n := n) hA h₀ (c + 1)
  filter_upwards [hC', eventually_mul_pow_mul_tinyError_le 2 0 c, ev_lam_ge 1, eventually_error_pos_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B vo hv hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, near, nearP⟩ := proj 𝒮 (fun _ => ()) v R B vo ⟨∅, fun _ _ _ => rfl⟩ hv
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [proj_const_eq_projInvariant, (inInvariantPolarCone_iff v).1 (inInvariantPolarCone_of_mean_eq_zero₂ hv.mean)] at near
  refine nearP.mono (anti c.le_succ) fun p h => ?_
  rw [proj_const_eq_projInvariant] at h
  have := dist_triangle_left ((𝒮 p).inc (pr0 (vo p))) 0 (A.reduceFiltration p.1 w)
  rw [← nrm, ← nrm, ((𝒮 p).inc_mean _).2, (mean_reduction_and_norm_reduction p.1 w).2, nrm.eq_1 w] at this
  linarith
end AbcFoundations.JetTheory
