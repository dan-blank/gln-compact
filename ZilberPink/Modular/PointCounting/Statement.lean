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

end

end ZilberPinkModular.GL
