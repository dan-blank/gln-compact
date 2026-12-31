import Mathlib
import AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.FormsCartierOperator

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

def VBs (z : F →ₐ[k] K₁) (P : HPlace k K₁) : ValuationSubring F :=
  P.1.comap z.toRingHom

def VBelow (z : F →ₐ[k] K₁) (P : HPlace k K₁) (V : HPlace k F) : Prop :=
  V.1 = VBs z P

def IsDivisorPullback (z : F →ₐ[k] K₁) (D : HDiv k F) (D' : HDiv k K₁) : Prop :=
  ∀ (P : HPlace k K₁) (T : K₁), IsUnif P T →
    (∀ (V : HPlace k F) (t : F), VBelow z P V → IsUnif V t →
      P.1.valuation (z t) ^ (D V) = P.1.valuation T ^ (D' P)) ∧
    ((∀ V : HPlace k F, ¬ VBelow z P V) → D' P = 0)

end G
end PadicSections

end
