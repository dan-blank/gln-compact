import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.DoubleCover
import AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.SmallLifts
import AnabelianGeometry.ProPGrothendieckConjecture.ExtendedStatement

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
theorem nonempty_algEquiv_padicAlgClosure (p : ℕ) [Fact p.Prime] (K k : Type) [Field K] [Field k] [IsAlgClosed k] [Algebra ℚ_[p] K] [Algebra K k] [Algebra ℚ_[p] k]
    [IsScalarTower ℚ_[p] K k] [FiniteDimensional ℚ_[p] K] [Algebra.IsAlgebraic K k] : Nonempty (k ≃ₐ[ℚ_[p]] Qb p) :=
  have : IsAlgClosure ℚ_[p] k := ⟨inferInstance, Algebra.IsAlgebraic.trans ℚ_[p] K _⟩
  ⟨IsAlgClosure.equiv ℚ_[p] _ _⟩
end ProPGrothendieck
