import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Irreducibility

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem valuation_le_iff_div_mem₄ {E : Type} [Field E] (W : ValuationSubring E) {a b : E} (hb : b ≠ 0) :
    W.valuation a ≤ W.valuation b ↔ a / b ∈ W := by
  rw [← W.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem valuation_algebraMap_le_zpow_iff_comap {K L : Type} [Field K] [Field L] [Algebra K L] (X : ValuationSubring L) (f t : K) (ht : t ≠ 0)
    (n : ℤ) : X.valuation (algebraMap K L f) ≤ X.valuation (algebraMap K L t) ^ n ↔
      (X.comap (algebraMap K L)).valuation f ≤ (X.comap (algebraMap K L)).valuation t ^ n := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀, valuation_le_iff_div_mem₄ _ ((map_ne_zero (algebraMap K L)).2 (zpow_ne_zero n ht)),
    valuation_le_iff_div_mem₄ _ (zpow_ne_zero _ ht), ValuationSubring.mem_comap, map_div₀]

theorem valuation_uniformizer_eq_valuation_uniformizer {F0 E : Type} [Field F0] [Field E] [Algebra F0 E] {x : B.HPlace F0 E} {s s' : E}
    (h : B.IsUnif x s) (h' : B.IsUnif x s') : x.1.valuation s = x.1.valuation s' :=
  le_antisymm (h'.2 s h.1) (h.2 s' h'.1)

theorem inRiemannRoch_algebraMap_pullback {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Field L]
    [Algebra k L] [Algebra K L] (bl : B.HPlace k L → B.HPlace ka K) (hbl : ∀ x, (bl x).1 = x.1.comap (algebraMap K L))
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ x, B.IsUnif x (algebraMap K L (pi (bl x) : K))) (D : B.HDiv ka K) (D' : B.HDiv k L)
    (hD : ∀ x, D' x = D (bl x)) (f : K) (hf : B.InL D f) : B.InL D' (algebraMap K L f) := by
  intro x s hs
  rw [← valuation_uniformizer_eq_valuation_uniformizer (hu x) hs, hD, valuation_algebraMap_le_zpow_iff_comap x.1 f _ (pi (bl x)).ne_zero, ← hbl]
  exact hf (bl x) _ (hpi (bl x))

theorem span_image_riemannRochSpace_le {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k] [Algebra ka k] [Field L]
    [Algebra k L] [Algebra K L] (hc : ∀ a, algebraMap K L (algebraMap ka K a) = algebraMap k L (algebraMap ka k a))
    (bl : B.HPlace k L → B.HPlace ka K) (hbl : ∀ x, (bl x).1 = x.1.comap (algebraMap K L))
    (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ x, B.IsUnif x (algebraMap K L (pi (bl x) : K))) (D : B.HDiv ka K) (D' : B.HDiv k L)
    (hD : ∀ x, D' x = D (bl x)) :
    Submodule.span k (algebraMap K L '' (B.LSp D : Set K)) ≤ B.LSp D' := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  induction hf using Submodule.span_induction with
  | mem f h => exact Submodule.subset_span (inRiemannRoch_algebraMap_pullback bl hbl pi hpi hu D D' hD f h)
  | zero => simp
  | add a b _ _ ha hb => simpa using Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have : algebraMap K L (r • a) = algebraMap ka k r • algebraMap K L a := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hc]
    rw [this]
    exact Submodule.smul_mem _ _ ha

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
