import AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (G)
def SpanningFamilyFormsRankBound : Prop := ∀ (X : Base p) (A : Arith X) (q : X.F →* G) (h m : ℕ) (ab : G → Fin h → ℤ_[p]) (c : Fin m → Fin h → ℂ_[p])
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  (π : GaM M → G) (g : Fin m → M), p ≠ 2 → ClosedSurfaceTowers.Spn A ⊤ (fun j v => form (c j) (ab (q v))) → Function.Surjective π →
  (∀ j, (∃ S, IsWeightOneUnramifiedHom p S (c j) (ab ∘ π)) ∧ HasAssociatedForm p (c j) (ab ∘ π) (g j)) → X.g ≤ Module.finrank (Qb p) (Submodule.span (Qb p) (Set.range g))
end
def padicFunctionFieldFirstProperty : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], PointsAndDerivationsExist p M
def aFE : Prop := ∀ (p : ℕ) [Fact p.Prime]
  (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M], WeightOneHomHasAssociatedForm p M
end ProPGrothendieck.MetabelianQuotients
