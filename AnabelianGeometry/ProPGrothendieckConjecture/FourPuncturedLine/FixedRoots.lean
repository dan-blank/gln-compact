import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.TripodAutomorphisms.SixMaps

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.MarkedLine Multiplicative
open scoped commutatorElement
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} {V : ValuationSubring Ω}
variable (p t) in
def shiftedRootSet (ε n : ℕ) : Set Ω := {r | (ε - r ^ p ^ n) ^ p = t}
variable (p t) in
def shiftedRootFixingSubgroup (ε n : ℕ) : Subgroup (Ω ≃ₐ[ℚ⟮t⟯] Ω) := fixingSubgroup _ (shiftedRootSet p t ε n)
variable {ε n : ℕ}
theorem algEquiv_adjoin_simple_fixes_gen (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) : γ t = t := γ.commutes (AdjoinSimple.gen ℚ t)
omit [Fact p.Prime] in
theorem map_mem_shiftedRootSet (γ : Ω ≃ₐ[ℚ⟮t⟯] Ω) {r} (h : r ∈ shiftedRootSet p t ε n) : γ r ∈ shiftedRootSet p t ε n := by
  simpa [shiftedRootSet, algEquiv_adjoin_simple_fixes_gen] using congrArg γ h
omit [Fact p.Prime] in
theorem ra_mem {γ} : γ ∈ shiftedRootFixingSubgroup p t ε n ↔ ∀ r ∈ shiftedRootSet p t ε n, γ r = r := mem_fixingSubgroup_iff _
instance shiftedRootFixingSubgroup_normal : (shiftedRootFixingSubgroup p t ε n).Normal := ⟨fun s h g => ra_mem.2 fun r m => by simp [ra_mem.1 h _ (map_mem_shiftedRootSet g.symm m)]⟩
variable [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω]
variable {X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))} {j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E} (o : ArisesFromFunctionField X j)
include o
end ProPGrothendieck.FourPuncturedLine
