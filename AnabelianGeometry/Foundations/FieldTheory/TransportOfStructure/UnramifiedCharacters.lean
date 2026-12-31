import AnabelianGeometry.Foundations.FieldTheory.TransportOfStructure.Subgroups
import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

section UnramifiedCharTransport
variable {E A A' : Type} [Field E] [Field A] [Field A'] [Algebra E A] [Algebra E A']
variable (φ : A ≃ₐ[E] A') (p : ℕ)

theorem unr_back {M₀ : Type} [Monoid M₀] (N : Subgroup (GaloisClosureAutGroup E A))
    (x : GaloisClosureAutGroup E A) (χ : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x) →* M₀)
    (hχ : (∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), (h : GaloisClosureAutGroup E A') ∈ SubgroupConjByFieldIso φ N → χ h = 1) ∧
      ∀ h : GeometricSpanWith p (SubgroupConjByFieldIso φ N) (ConjByFieldIso φ x), ∀ W : ValuationSubring A', W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A') W → χ h = 1) :
    (∀ h : GeometricSpanWith p N x, (h : GaloisClosureAutGroup E A) ∈ N → (χ.comp (GeometricSpanCongr φ p N x).toMonoidHom) h = 1) ∧
      ∀ h : GeometricSpanWith p N x, ∀ W : ValuationSubring A, W ≠ ⊤ →
        IsInertiaElement (h : GaloisClosureAutGroup E A) W → (χ.comp (GeometricSpanCongr φ p N x).toMonoidHom) h = 1 :=
  ⟨fun h hN => hχ.1 (GeometricSpanCongr φ p N x h) ((subgroupConjByFieldIso_mem φ N h).mpr hN),
    fun h W hW hI => hχ.2 (GeometricSpanCongr φ p N x h) (ValuationSubringImageUnderIso φ W) ((valuationSubringImageUnderIso_top φ W).not.mpr hW)
      ((isInertiaElement_conjByFieldIso_iff φ h W).mpr hI)⟩

end UnramifiedCharTransport

end G
end PadicSections
