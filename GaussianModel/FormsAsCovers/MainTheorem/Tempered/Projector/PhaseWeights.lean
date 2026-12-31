import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.NewtonOperatorOrders
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Leaf

open Infinity Infinity.Newton Infinity.Tail Finset MeasureTheory
open scoped ContDiff ComplexConjugate

variable {n : ℕ} {w w' : ℤ} {f g : Flat n → ℂ} {Ω : Type} [MeasurableSpace Ω]

def Spin (w : ℤ) (f : Flat n → ℂ) : Prop := ∀ u : ℂ, ‖u‖ = 1 → ∀ v, f (u • v) = u ^ w * f v

theorem Spin.mul (a : Spin w f) (b : Spin w' g) : Spin (w + w') fun v => f v * g v := fun u o v => by
  simp only [a u o, b u o, zpow_add₀ (norm_ne_zero_iff.1 (o ▸ one_ne_zero))]; ring

theorem Spin.neg (a : Spin w f) : Spin w (-f ·) := fun u o v => by simp [a u o]

theorem Spin.div (a : Spin w f) (c : ℂ) : Spin w (f · / c) := fun u o v => by simp [a u o, mul_div_assoc]

theorem Spin.coord (e : Bool) (a) : Spin (if e then -1 else 1) fun v : Flat n => tw e (v a) := fun u o v => by
  cases e <;> simp [Complex.inv_eq_conj o]

structure BumpWithPhaseWeight (n : ℕ) extends Bump n where
  w : ℤ
  spin : Spin w toFun

instance : Coe (BumpWithPhaseWeight n) (Bump n) := ⟨BumpWithPhaseWeight.toBump⟩

end FormsAsCovers.Summit.Tempered.Leaf
