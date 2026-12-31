import AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelPowers
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

def TwistedKaehlerDifferential (_σ : ConstantPreservingAut₃ k F) : Type u := KaehlerDifferential k F

instance twistedKaehler_addCommGroup (σ : ConstantPreservingAut₃ k F) : AddCommGroup (TwistedKaehlerDifferential σ) :=
  inferInstanceAs (AddCommGroup (KaehlerDifferential k F))

instance twistedKaehlerDifferential_module (σ : ConstantPreservingAut₃ k F) : Module F (TwistedKaehlerDifferential σ) :=
  Module.compHom (KaehlerDifferential k F) σ.σ.toRingHom

instance twistedKaehler_module_constants (σ : ConstantPreservingAut₃ k F) : Module k (TwistedKaehlerDifferential σ) :=
  Module.compHom (KaehlerDifferential k F) (σ.σ.toRingHom.comp (algebraMap k F))

instance twistedKaehlerDifferential_isScalarTower (σ : ConstantPreservingAut₃ k F) : IsScalarTower k F (TwistedKaehlerDifferential σ) :=
  ⟨fun c f ω => by
    show σ.σ (c • f) • (show KaehlerDifferential k F from ω) =
      σ.σ (algebraMap k F c) • σ.σ f • (show KaehlerDifferential k F from ω)
    rw [Algebra.smul_def, map_mul, mul_smul]⟩

end

end O
end PadicSections
