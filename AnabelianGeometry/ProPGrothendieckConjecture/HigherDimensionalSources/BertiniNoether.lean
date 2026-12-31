import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.HigherDimensionalSources
open MvPolynomial

def BN' : Prop :=
  ∀ (k k' : Type) [Field k] [IsAlgClosed k] [Field k'] [IsAlgClosed k'] (σ : Type) [Finite σ]
    (f : MvPolynomial σ (Polynomial k)) (u : Polynomial k →+* k'), Function.Injective u →
    Irreducible (MvPolynomial.map u f) →
    {a : k | ¬ Irreducible (MvPolynomial.map (Polynomial.evalRingHom a) f)}.Finite

example : BN' ↔ BertiniNoether₂ :=
  ⟨fun h k k' σ _ _ _ _ _ u f => h k k' σ f u, fun h k k' _ _ _ _ σ _ f u => h k k' σ u f⟩

end ProPGrothendieck.HigherDimensionalSources
