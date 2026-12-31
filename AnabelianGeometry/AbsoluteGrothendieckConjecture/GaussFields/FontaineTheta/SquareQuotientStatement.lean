import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.FontaineTheta.Statement

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

def af1_A2Functorial (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] (f : R →+* S)
    (ξR : WittVector p (PreTilt R p)) (ξS : WittVector p (PreTilt S p)),
    af1_NoPTorsion S p → af1_IsKerGen S p ξS → fontaineTheta R p ξR = 0 →
    ∃ g : (WittVector p (PreTilt R p) ⧸ span {ξR ^ 2}) →+* (WittVector p (PreTilt S p) ⧸ span {ξS ^ 2}),
      ∀ a, g (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (WittVector.map (af1_tiltMap p f) a)

end

end AbsoluteGrothendieck.GaussFields.H1
