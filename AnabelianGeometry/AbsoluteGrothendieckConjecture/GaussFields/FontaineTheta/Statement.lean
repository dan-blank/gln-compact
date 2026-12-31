import Mathlib

namespace AbsoluteGrothendieck.GaussFields.H1

open WittVector Ideal

noncomputable section

section Single

variable (R : Type*) [CommRing R] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R]

def af1_NoPTorsion : Prop := ∀ r : R, (p : R) * r = 0 → r = 0

def isSemiperfectModP : Prop := Function.Surjective (frobenius (ModP R p) p)

def af1_IsKerGen (ξ : WittVector p (PreTilt R p)) : Prop :=
  fontaineTheta R p ξ = 0 ∧
    ∀ x : PreTilt R p, PreTilt.coeff 0 x = 0 → ∃ y, x = ξ.coeff 0 * y

def af1_KerTheta : Prop :=
  ∀ ξ : WittVector p (PreTilt R p), af1_NoPTorsion R p → af1_IsKerGen R p ξ →
    RingHom.ker (fontaineTheta R p) = span {ξ}

end Single

section Natural

variable (p : ℕ) [Fact p.Prime]

def af1_modPMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    ModP R p →+* ModP S p :=
  Ideal.quotientMap (span {(p : S)}) f (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap, map_natCast]
    exact Ideal.mem_span_singleton_self _)

def af1_tiltMap {R S : Type*} [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)]
    [Fact ¬IsUnit (p : S)] (f : R →+* S) : PreTilt R p →+* PreTilt S p :=
  Perfection.map p (af1_modPMap p f)

def af1_ThetaNatural : Prop :=
  ∀ (R S : Type*) [CommRing R] [CommRing S] [Fact ¬IsUnit (p : R)] [Fact ¬IsUnit (p : S)]
    [IsAdicComplete (span {(p : R)}) R] [IsAdicComplete (span {(p : S)}) S] (f : R →+* S),
    (fontaineTheta S p).comp (WittVector.map (af1_tiltMap p f)) = f.comp (fontaineTheta R p)

end Natural

end

end AbsoluteGrothendieck.GaussFields.H1
