import GaussianModel.Arakelov.Lattices.RanksAndHeights

noncomputable section
namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent GaussianCohomology Function Submodule
open scoped ENNReal
variable [Ground] {J J' : Type} {U U' U'' X : Submodule Tame (J →₀ Tame)} {V V' Y : Submodule Tame (J' →₀ Tame)}
  {f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame} {D D' : L.Div} {x y : Tame} {b ε : ℝ}

theorem within_const (c : R) : (Tame.ofConst c).Within 0 := Lin.Map.mor_zero_iff.2 (neutral_const c)
theorem _root_.Arakelov.Tame.Within.mono (h : x.Within D) (l : D ≤ D') : x.Within D' := Lin.Map.Mor.mono h (fun _ => le_rfl) fun _ => l
theorem _root_.Arakelov.Tame.Within.add (h : x.Within D) (k : y.Within D) : (x + y).Within D := Lin.Map.Mor.add h k
@[simp] theorem within_zero : (0 : Tame).Within D := Lin.Map.Mor.zero
@[simp] theorem within_one : (1 : Tame).Within 0 := by simpa using within_const 1

theorem _root_.Arakelov.Tame.Within.mul (h : x.Within D) (k : y.Within D') : (x * y).Within (D + D') :=
  ((Lin.Map.Mor.add_const k D).mono (by simp) (by simp [add_comm])).comp h

structure Poles (D : L.Div) (f : (J →₀ Tame) →ₗ[Tame] J' →₀ Tame) : Prop where
  nonneg : 0 ≤ D
  within (j j') : (f (.single j 1) j').Within D

theorem Poles.id : Poles (J := J) 0 .id := ⟨le_rfl, fun j j' => by by_cases h : j = j' <;> simp [h]⟩

@[simps] def twisted (b : ℝ) (p : 0 ≤ b) : Height (Submodule Tame (J →₀ Tame)) where
  __ := height
  toFun X := hgt X + b * rank.real X ⊥
  nonneg _ := add_nonneg (height_submodule_nonneg _) (mul_nonneg p (by simp))
  submodular h k := by rw [rank_real_inf h, rank_real_sup h k]; have := height.submodular h k; simp only [height_toFun] at this; linarith

end Arakelov.Lattice
