import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.RelationPreservingAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.BranchResidues.WeightOneCuspForm

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.CrossedProductTowers.E3
variable {X : Ctx p} {A : Arith X}

theorem galois_exists_algEquiv_of_embeddings_agree₂ {F K C : Type} [Field F] [Field K] [Field C] [Algebra F K] [Normal F K] (io io' : K →+* C)
    (h : ∀ a : F, io (algebraMap F K a) = io' (algebraMap F K a)) : ∃ σ : K ≃ₐ[F] K, ∀ x, io (σ x) = io' x := by
  let _ : Algebra K C := io.toAlgebra
  let _ : Algebra F C := (io.comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ϕ : K →ₐ[F] C := { io' with commutes' := fun a => (h a).symm }
  refine ⟨ϕ.restrictNormal' K, fun x => ?_⟩
  exact ϕ.restrictNormal_commutes K x

end
end AbsoluteGrothendieck.W82.Ls
