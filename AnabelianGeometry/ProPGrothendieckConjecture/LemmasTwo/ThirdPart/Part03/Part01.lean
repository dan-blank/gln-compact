import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
section
open AbsoluteGenusZero Module
variable {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra Ω Ω'] {r : ℕ} (C : Fin r → IntermediateField Ω Ω')
structure PrimeFreeCorrespondence where
  (i j : Fin r)
  a : Ω' ≃ₐ[Ω] Ω'
  N : OpenNormalSubgroup (Ge (C j))
  f : N → Ge (C i)
  h : ∀ u z, (f u).1 (a z) = a (u.1.1 z)
variable {C} {l : ℕ} [Fact l.Prime]
def RealizesCorrespondenceSum (x : PrimeFreeCorrespondence C →₀ ℚ) (ε : End ℂ_[l] (CurveHomProduct l C)) : Prop := ∃ B : PrimeFreeCorrespondence C → End ℂ_[l] (CurveHomProduct l C), ε = (x.sum fun c q => (q : ℂ_[l]) • B c) ∧ ∀ c ∈ x.support, ∀ v, (∀ k ≠ c.j, B c v k = 0) ∧
  ∀ u : c.N, (B c v c.j).1 u = ∑ᶠ t : Ge (C c.j) ⧸ c.N.toSubgroup, (v c.i).1 (c.f (MulAut.conjNormal (H := c.N.toSubgroup) t.out u))
end
end ProPGrothendieck.MotivicMarkedExtensions.ProPCurves.G
