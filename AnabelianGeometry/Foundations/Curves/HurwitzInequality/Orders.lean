import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses

noncomputable section

namespace PadicSections
namespace G

open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_uniformizer_pos {V : HPlace k F} {t : F} (ht : IsUnif V t) : 0 < V.1.valuation t :=
  zero_lt_iff.2 (Voc_unif_ne_zero V ht)

theorem valuation_unif_zpow_le_iff₄ {V : HPlace k F} {t : F} (ht : IsUnif V t) (a b : ℤ) :
    V.1.valuation t ^ a ≤ V.1.valuation t ^ b ↔ b ≤ a :=
  zpow_le_zpow_iff_right_of_lt_one₀ (valuation_uniformizer_pos ht) ht.1

theorem inRiemannRoch_zero (D : HDiv k F) : InL D (0 : F) := fun V t ht => by simp

theorem inRiemannRoch_add {D : HDiv k F} {f g : F} (hf : InL D f) (hg : InL D g) :
    InL D (f + g) :=
  fun V t ht => (V.1.valuation.map_add f g).trans (max_le (hf V t ht) (hg V t ht))

theorem placeOrd_inL_smul {D : HDiv k F} (c : k) {f : F} (hf : InL D f) : InL D (c • f) :=
  fun V t ht => by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans (hf V t ht)

theorem inRiemannRoch_mono {D D' : HDiv k F} (hle : D ≤ D') {f : F} (hf : InL D f) : InL D' f :=
  fun V t ht => (hf V t ht).trans ((valuation_unif_zpow_le_iff₄ ht _ _).2 (by have := hle V; omega))

def RiemannRochSubspace (D : HDiv k F) : Submodule k F where
  carrier := {f | InL D f}
  zero_mem' := inRiemannRoch_zero D
  add_mem' := inRiemannRoch_add
  smul_mem' := placeOrd_inL_smul

theorem riemannRochSpace_eq_riemannRochSubspace (D : HDiv k F) : LSp D = RiemannRochSubspace D := by
  unfold LSp
  exact Submodule.span_eq (RiemannRochSubspace D)

theorem mem_riemannRochSpace_iff₂ (D : HDiv k F) (f : F) : f ∈ LSp D ↔ InL D f := by
  rw [riemannRochSpace_eq_riemannRochSubspace]; rfl

end G
end PadicSections
