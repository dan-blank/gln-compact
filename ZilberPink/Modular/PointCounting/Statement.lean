import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.GL

noncomputable section

open Filter Topology ZilberPinkModular.F

structure Dat where
  n : ℕ
  Gs : Finset (MvPolynomial (Fin n) ℂ)
  a : Fin n → Fin n
  Cm : Finset (Fin n)
  haa : ∀ i, a (a i) = a i
  hCm : ∀ i, a i ∈ Cm → i ∈ Cm

abbrev Ent (n : ℕ) : Type := Fin n × Fin 2 × Fin 2

abbrev IntMatrixTuple (n : ℕ) : Type := Fin n → Matrix (Fin 2) (Fin 2) ℤ

abbrev Chc (n : ℕ) : Type := ℕ → X n 0 → IntMatrixTuple n

def toC {n : ℕ} (g : IntMatrixTuple n) : Fin n → Matrix (Fin 2) (Fin 2) ℂ :=
  fun i => (g i).map (fun x : ℤ => (x : ℂ))

def entM {n : ℕ} (G : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : Ent n → ℂ :=
  fun e => G e.1 e.2.1 e.2.2

def TT (T : ℕ → ℝ) : Prop := Tendsto T Hy atTop ∧ ∀ m, 1 ≤ T m

def locSet {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Set (Fin n → ℚ) :=
  {μ | ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c : ℝ, ∀ x ∈ S m,
    |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η}

def Loc {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Submodule ℚ (Fin n → ℚ) where
  carrier := locSet T S
  zero_mem' := by
    intro η _
    refine ⟨0, Filter.Eventually.of_forall fun m => ⟨0, fun x _ => ?_⟩⟩
    simp
  add_mem' := by
    intro μ ν hμ hν η hη
    obtain ⟨C1, h1⟩ := hμ η hη
    obtain ⟨C2, h2⟩ := hν η hη
    refine ⟨C1 + C2, (h1.and h2).mono fun m hm => ?_⟩
    obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := hm
    refine ⟨c1 + c2, fun x hx => ?_⟩
    have e : ∑ j, (((μ + ν) j : ℚ) : ℝ) * (x.1 j).im =
        (∑ j, (μ j : ℝ) * (x.1 j).im) + ∑ j, (ν j : ℝ) * (x.1 j).im := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply, Rat.cast_add, add_mul]
    have a1 := abs_le.mp (hc1 x hx)
    have a2 := abs_le.mp (hc2 x hx)
    have e2 : (C1 + C2) * T m ^ η = C1 * T m ^ η + C2 * T m ^ η := by ring
    rw [e, abs_le, e2]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  smul_mem' := by
    intro q μ hμ η hη
    obtain ⟨C, h⟩ := hμ η hη
    refine ⟨|(q : ℝ)| * C, h.mono fun m hm => ?_⟩
    obtain ⟨c, hc⟩ := hm
    refine ⟨(q : ℝ) * c, fun x hx => ?_⟩
    have e : ∑ j, (((q • μ) j : ℚ) : ℝ) * (x.1 j).im = (q : ℝ) * ∑ j, (μ j : ℝ) * (x.1 j).im := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
      ring
    rw [e, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc x hx) (abs_nonneg _)

def HasStableLocalForms {n : ℕ} (T : ℕ → ℝ) (S : Seq n 0) : Prop :=
  ∀ S' : Seq n 0, IsSubsequenceOfSets S' S → Big T S' → Loc T S' = Loc T S

def BigHasMaximalBigSubset : Prop :=
  ∀ (n : ℕ) (T : ℕ → ℝ) (S : Seq n 0), Big T S → ∃ S' : Seq n 0, IsSubsequenceOfSets S' S ∧ Big T S' ∧ HasStableLocalForms T S'

def ArcRel (D : Dat) (G : Fin D.n → Matrix (Fin 2) (Fin 2) ℂ) (z : Fin D.n → ℂ) : Prop :=
  modularJTuple z ∈ ZeroSet D.Gs ∧ ∀ i : Fin D.n, 0 < (z i).im ∧ (G i).det ≠ 0 ∧
    G i 0 0 * z (D.a i) + G i 0 1 = z i * (G i 1 0 * z (D.a i) + G i 1 1) ∧
    (i ∈ D.Cm → G i 1 0 ≠ 0)

structure Frm (D : Dat) where
  Nt : ℕ
  ℓ : ℕ
  ℓ1 : ℕ
  na : ℕ
  emb : ℕ → X D.n 0 → X Nt ℓ
  gOf : ℕ → X Nt ℓ → Fin D.n → Matrix (Fin 2) (Fin 2) ℂ
  zeta : ℕ → X Nt ℓ → Fin D.n → ℂ
  f : Fin na → ℕ → X Nt ℓ → ℂ
  h : ℕ → X Nt ℓ →ₗ[ℂ] (Fin ℓ1 → ℂ)
  eg : Ent D.n → Fin Nt
  g0 : ℕ → Ent D.n → ℤ
  Mp : Fin ℓ → Fin D.n → ℚ

open Classical in
def Frm.FrameCoordinatePoints {D : Dat} (Fr : Frm D) (S : Seq D.n 0) : Seq Fr.Nt Fr.ℓ :=
  fun m => (S m).image (Fr.emb m)

open Classical in
def Frm.pull {D : Dat} (Fr : Frm D) (S : Seq D.n 0) (S' : Seq Fr.Nt Fr.ℓ) : Seq D.n 0 :=
  fun m => (S m).filter (fun x => Fr.emb m x ∈ S' m)

structure Frm.Spec {D : Dat} (Fr : Frm D) (T : ℕ → ℝ) (N : ℕ → Fin D.n → ℕ) (S : Seq D.n 0)
    (g : Chc D.n) (Λ : Submodule ℚ (Fin D.n → ℚ))
    (Pm : Ent D.n → ℕ → MvPolynomial (Ent D.n) ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Fr.emb m) (S m : Set (X D.n 0))
  base : Base T (Fr.FrameCoordinatePoints S)
  gen_inF : ∀ i, InF T (Fr.FrameCoordinatePoints S) (Fr.f i)
  gen_zero : ∀ i, EventuallyForAllInSeq (Fr.FrameCoordinatePoints S) (fun m x => Fr.f i m x = 0)
  gen_poly : ∀ e, ∃ i, ∀ m x, Fr.f i m x = MvPolynomial.eval (entM (Fr.gOf m x)) (Pm e m)
  g_at : ∀ m, ∀ x ∈ S m, Fr.gOf m (Fr.emb m x) = toC (g m x)
  z_at : ∀ m, ∀ x ∈ S m, Fr.zeta m (Fr.emb m x) = x.1
  indexMap_injective : Function.Injective Fr.eg
  g_aff : ∀ m x (e : Ent D.n),
    entM (Fr.gOf m x) e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Fr.eg e)
  zeta_aff : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin D.n → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin D.n → ℂ)),
    (∀ x, Fr.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ T m ^ C * ‖x‖
  E_eq : ∀ m x, x.2 = fun i => ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * Fr.zeta m x j
  ell_eq : Fr.ℓ + Module.finrank ℚ Λ = D.n
  Mp_indep : ∀ κ : Fin Fr.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Fr.Mp i) ∉ Λ
  ℓ1_le : Fr.ℓ1 ≤ Fr.ℓ
  h_const : ∀ᶠ m in Hy, ∀ x ∈ Fr.FrameCoordinatePoints S m, ∀ x' ∈ Fr.FrameCoordinatePoints S m, Fr.h m x = Fr.h m x'
  h_bound : Fr.ℓ1 = Fr.ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X Fr.Nt Fr.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Fr.h m x - Fr.h m x'‖)
  encode : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.FrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → ArcRel D (Fr.gOf m x) (Fr.zeta m x)
  rigid : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.FrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → Fr.gOf m x = Fr.gOf m x₀ → Fr.zeta m x = Fr.zeta m x₀ → x = x₀

def G3cell : Prop :=
  PigeonholeFinite → PigeonholeCover → ∀ (α : Type) (T : ℕ → ℝ), TT T → ∀ (S : SeqOf α) (k : ℕ)
    (φ : Fin k → ℕ → α → ℂ),
    (∀ i, ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in Hy, ∃ c : ℂ, ∀ x ∈ S m, ‖φ i m x - c‖ ≤ C * T m ^ η) →
    Big T S → ∃ (S' : SeqOf α) (x0 : ℕ → α) (η' : ℝ), IsSubsequenceOfSets S' S ∧ Big T S' ∧ 0 < η' ∧
      (∀ᶠ m in Hy, x0 m ∈ S' m) ∧ ∀ i, EventuallyForAllInSeq S' (fun m x => ‖φ i m x - φ i m (x0 m)‖ ≤ T m ^ (-η'))

def SubspaceBasisComplement : Prop :=
  ∀ (n : ℕ) (Λ : Submodule ℚ (Fin n → ℚ)),
    ∃ (s' ℓ : ℕ) (μ : Fin s' → Fin n → ℚ) (μ' : Fin ℓ → Fin n → ℚ) (κ : Fin n → Fin s' → ℚ)
      (κ' : Fin n → Fin ℓ → ℚ),
      s' + ℓ = n ∧ LinearIndependent ℚ μ ∧ Submodule.span ℚ (Set.range μ) = Λ ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) = ∑ i, κ j i • μ i + ∑ i, κ' j i • μ' i) ∧
      (∀ j, (Pi.single j (1 : ℚ) : Fin n → ℚ) ∈ Λ ↔ κ' j = 0) ∧
      (∀ x : Fin ℓ → ℚ, (∑ i, x i • μ' i) ∈ Λ → x = 0) ∧
      ∀ u : Fin s' → ℂ, Function.Injective fun τE : (Fin s' → ℂ) × (Fin ℓ → ℂ) =>
        fun j => ∑ i, ((κ j i : ℚ) : ℂ) * (u i + τE.1 i) + ∑ i, ((κ' j i : ℚ) : ℂ) * τE.2 i

def Exit4 {N ℓ a ℓ₁ k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ y : ℂ → X N ℓ, AnalyticAt ℂ y 0 ∧ y 0 = x ∧ deriv y 0 ≠ 0 ∧
    ∀ᶠ u in 𝓝 0, (∀ i, f i m (y u) = 0) ∧ h m (y u) = h m x ∧
      (fun i => (y u).1 (J i)) = fun i => x.1 (J i)

def Exit5 {N ℓ a ℓ₁ k : ℕ} (f : Fin a → ℕ → X N ℓ → ℂ) (h : ℕ → X N ℓ →ₗ[ℂ] (Fin ℓ₁ → ℂ))
    (J : Fin k → Fin N) (m : ℕ) (x : X N ℓ) : Prop :=
  ∃ Θ : (Fin k → ℂ) → X N ℓ, AnalyticAt ℂ Θ 0 ∧ Θ 0 = x ∧
    ∀ᶠ v in 𝓝 0, (∀ i, f i m (Θ v) = 0) ∧ h m (Θ v) = h m x ∧
      (fun i => (Θ v).1 (J i)) = fun i => x.1 (J i) + v i

end

end ZilberPinkModular.GL
