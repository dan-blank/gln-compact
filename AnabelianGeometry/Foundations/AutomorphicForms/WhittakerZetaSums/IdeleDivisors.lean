import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.Statement
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.DimensionDrop
import AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem ideleDivisor₂_uniq (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) {x : Ide ka K}
    {D D' : B.HDiv ka K} (h : IsIdDiv x D) (h' : IsIdDiv x D') : D = D' := by
  ext V
  obtain ⟨t, ht⟩ := hu V
  have e := (h V t ht).symm.trans (h' V t ht)
  have h0 : 0 < V.1.valuation t := zero_lt_iff.2 (B.Voc_unif_ne_zero V ht)
  exact zpow_right_injective₀ h0 ht.1.ne e

theorem ideleDivisor₂_isInv {x : Ide ka K} {D : B.HDiv ka K} (h : IsIdDiv x D) : IsIdDiv x⁻¹ (-D) := by
  intro V t ht
  have e : ((x⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) V = ((x : B.HPlace ka K → Kˣ) V)⁻¹ := rfl
  rw [e, Units.val_inv_eq_inv_val, map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]

theorem ideleDivisor₂_isMul {x y : Ide ka K} {D D' : B.HDiv ka K} (h : IsIdDiv x D) (h' : IsIdDiv y D') :
    IsIdDiv (x * y) (D + D') := by
  intro V t ht
  have e : ((x * y : Ide ka K) : B.HPlace ka K → Kˣ) V =
      (x : B.HPlace ka K → Kˣ) V * (y : B.HPlace ka K → Kˣ) V := rfl
  rw [e, Units.val_mul, map_mul, h V t ht, h' V t ht, Finsupp.add_apply,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]

theorem ideleDivisor₂_isPiE {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) (E : B.HDiv ka K) :
    IsIdDiv (piE pi E) E := by
  intro V t ht
  have e : ((piE pi E : Ide ka K) : B.HPlace ka K → Kˣ) V = pi V ^ E V := rfl
  rw [e, Units.val_zpow_eq_zpow_val, map_zpow₀, PadicSections.K.RiemannRochSubspace₂.unif_val_eq V (hpi V) ht]

theorem ideleDivisor₂_deg0 : (0 : B.HDiv ka K).deg = 0 := by
  simp [B.HDiv.deg]

end FunctionFieldLFunctionRoots
end G
end PadicSections
