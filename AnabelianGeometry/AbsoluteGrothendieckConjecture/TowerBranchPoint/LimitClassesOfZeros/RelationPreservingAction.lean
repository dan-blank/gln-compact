import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ActionOnTower.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.MultiplicityOneClass

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3
variable {X : Ctx p} {A : Arith X}

theorem aeval_comp_eq_map_aeval {K L : Type} [Field K] [Field L] [Algebra (Qb p) K] [Algebra (Qb p) L] (φ : K ≃+* L)
    (hφ : ∀ s, φ (algebraMap (Qb p) K s) = algebraMap (Qb p) L s) {m : ℕ} (v : Fin m → K)
    (P : MvPolynomial (Fin m) (Qb p)) : MvPolynomial.aeval (fun j => φ (v j)) P = φ (MvPolynomial.aeval v P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h1 := MvPolynomial.eval₂_comp_left (φ : K →+* L) (algebraMap (Qb p) K) v P
  have h2 : (φ : K →+* L).comp (algebraMap (Qb p) K) = algebraMap (Qb p) L := RingHom.ext hφ
  rw [h2] at h1
  exact h1.symm

end
end AbsoluteGrothendieck.W82.Ls
