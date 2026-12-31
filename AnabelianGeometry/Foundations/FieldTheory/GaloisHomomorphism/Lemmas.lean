import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.FractionFieldAutomorphism

noncomputable section

namespace PadicSections
namespace G
namespace TranscendenceDegreeCharP

theorem trdeg_eq_of_alg (k S A : Type) [Field k] [CommRing S] [IsDomain S] [Field A] [Algebra k S]
    [Algebra k A] [Algebra S A] [IsScalarTower k S A] [FaithfulSMul S A]
    [Algebra.IsAlgebraic S A] : Algebra.trdeg k S = Algebra.trdeg k A := by
  have h := trdeg_add_eq k S (A := A)
  have h0 : Algebra.trdeg S A = 0 := trdeg_eq_zero
  rw [h0, add_zero] at h
  exact h

end TranscendenceDegreeCharP
end G
end PadicSections
