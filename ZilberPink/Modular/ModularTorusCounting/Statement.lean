import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.Modular.Tower.Defs
import ZilberPink.Modular.Tower.Statement
import ZilberPink.Modular.ConvergentSeries.Statement
import ZilberPink.Modular.PointCounting.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.MixedModularTorusCount

noncomputable section

open Filter Topology ZilberPinkModular.F

def cZ {ι : Type} (d : ι → ℤ) : ι → ℂ := fun e => ((d e : ℤ) : ℂ)

structure Model where
  K : ℕ
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  L : Type
  Rl : ℕ → (ι → ℂ) → (Fin K → ℂ) → Prop
  Gd : ℕ → (ι → ℤ) → (Fin K → ℂ) → Prop
  R : L → ℕ → (Fin K → ℂ) → MvPolynomial ι ℂ

attribute [instance] Model.fin Model.deq

abbrev Chc (M : Model) : Type := ℕ → X M.K 0 → (M.ι → ℤ)

structure Frm (M : Model) where
  Nt : ℕ
  ℓ : ℕ
  ℓ1 : ℕ
  na : ℕ
  emb : ℕ → X M.K 0 → X Nt ℓ
  gOf : ℕ → X Nt ℓ → M.ι → ℂ
  zeta : ℕ → X Nt ℓ → Fin M.K → ℂ
  f : Fin na → ℕ → X Nt ℓ → ℂ
  h : ℕ → X Nt ℓ →ₗ[ℂ] (Fin ℓ1 → ℂ)
  eg : M.ι → Fin Nt
  g0 : ℕ → M.ι → ℤ
  Mp : Fin ℓ → Fin M.K → ℚ

open Classical in
def Frm.ModelFrameCoordinatePoints {M : Model} (Fr : Frm M) (S : Seq M.K 0) : Seq Fr.Nt Fr.ℓ :=
  fun m => (S m).image (Fr.emb m)

structure Frm.Spec {M : Model} (Fr : Frm M) (T : ℕ → ℝ) (S : Seq M.K 0) (g : Chc M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (Fr.emb m) (S m : Set (X M.K 0))
  base : Base T (Fr.ModelFrameCoordinatePoints S)
  gen_inF : ∀ i, InF T (Fr.ModelFrameCoordinatePoints S) (Fr.f i)
  gen_zero : ∀ i, EventuallyForAllInSeq (Fr.ModelFrameCoordinatePoints S) (fun m x => Fr.f i m x = 0)
  gen_poly : ∀ e, ∃ i, ∀ m x, Fr.f i m x = MvPolynomial.eval (Fr.gOf m x) (Pm e m)
  g_at : ∀ m, ∀ x ∈ S m, Fr.gOf m (Fr.emb m x) = cZ (g m x)
  z_at : ∀ m, ∀ x ∈ S m, Fr.zeta m (Fr.emb m x) = x.1
  indexMap_injective : Function.Injective Fr.eg
  g_aff : ∀ m x (e : M.ι), Fr.gOf m x e = (Fr.g0 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (Fr.eg e)
  zeta_aff : ∃ C : ℝ, ∀ᶠ m in Hy, ∃ (ζ0 : Fin M.K → ℂ) (Lz : X Fr.Nt Fr.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, Fr.zeta m x = ζ0 + Lz x) ∧ ∀ x, ‖Lz x‖ ≤ T m ^ C * ‖x‖
  E_eq : ∀ m x, x.2 = fun i => ∑ j, ((Fr.Mp i j : ℚ) : ℂ) * Fr.zeta m x j
  ell_eq : Fr.ℓ + Module.finrank ℚ Λ = M.K
  Mp_indep : ∀ κ : Fin Fr.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • Fr.Mp i) ∉ Λ
  ℓ1_le : Fr.ℓ1 ≤ Fr.ℓ
  h_const : ∀ᶠ m in Hy, ∀ x ∈ Fr.ModelFrameCoordinatePoints S m, ∀ x' ∈ Fr.ModelFrameCoordinatePoints S m, Fr.h m x = Fr.h m x'
  h_bound : Fr.ℓ1 = Fr.ℓ → ∃ C : ℝ, ∀ᶠ m in Hy, ∀ x x' : X Fr.Nt Fr.ℓ,
    ‖x.2 - x'.2‖ ≤ T m ^ C * (‖x.1 - x'.1‖ + ‖Fr.h m x - Fr.h m x'‖)
  encode : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → M.Rl m (Fr.gOf m x) (Fr.zeta m x)
  rigid : ∀ᶠ m in Hy, ∀ x₀ ∈ Fr.ModelFrameCoordinatePoints S m, ∀ᶠ x in 𝓝 x₀, (∀ i, Fr.f i m x = 0) →
    Fr.h m x = Fr.h m x₀ → Fr.gOf m x = Fr.gOf m x₀ → Fr.zeta m x = Fr.zeta m x₀ → x = x₀

abbrev Kap (n k : ℕ) : Type := Fin n ⊕ Fin k

abbrev Dta (c c' : ℕ) : Type := (Fin c × Fin 2 × Fin 2) ⊕ Fin c'

end

end ZilberPinkModular.MixedModularTorusCount
