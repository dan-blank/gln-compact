import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CrossedProducts
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.GaloisAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Theorems
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.Openness
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DegreeTwoStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Abelianisation.Forms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.OpenSubgroups.UniformWeights
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.PowerSeriesFactorial.UniqueFactorisation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionLeafModule
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafForms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.ConnectionRules
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Functoriality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SenOperator.Jets
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.PrimitiveRow
import AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.Attained
import Mathlib.LinearAlgebra.Dimension.Localization
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.ClassNonvanishing.DifferenceEquation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.OneRelator.Corestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.Corestriction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.PadicDivision
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.DiscriminantExponent.Localization
import Mathlib.Tactic.Module
import Mathlib.RingTheory.Localization.Integer
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.GroupDeterminant
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Valuation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.LevelRaising.Pushforward
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorAction.RelatorCrossedHoms
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.FoxCalculus.DenseGenerators
import Mathlib.RingTheory.Finiteness.Cardinality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.DemushkinWeights.WeightOrthogonality
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.TruncatedSeries.Ring
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.FibreEigenvectors
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.TorsionTranslation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.RowsAndColumns
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulPlane.FibreLinearAlgebra
import AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.InertiaExtension.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.HolonomyArgument.Basic
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerExistence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Lattice.LatticeSpan
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Visibility.VisiblePoints
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.UnconditionalResults
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements

open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Mod Pt)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl (cl_beta_sub)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (ClassesOfPoint)


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_beta_inj (hI : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a b : M.B} (h : z.β a = z.β b) :
    a = b := by
  obtain ⟨-, ⟨c, hc, hb⟩, -⟩ := hI X M z
  have h1 := hb (a - b)
  rw [cl_beta_sub, h, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl


namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section St
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Step)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl (cl_beta_add cluster_add_beta_pow_smul
  exists_eq_add_beta_of_cluster₂)
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cl_cnt (hI : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {n n' : ℕ} (R : Fin n → z.G.CC)
    (R' : Fin n' → z'.G.CC) (hR : Function.Injective R) (hRs : z.Reps (Finset.univ.image R))
    (hR' : Function.Injective R') (hRs' : z'.Reps (Finset.univ.image R'))
    (par : Fin n' → Fin n) (clu : Fin n' → M.B) (hc : ∀ x', s.Clu (R' x') (R (par x') + z.β (clu x')))
    (x : Fin n) (b : M.B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i), z'.m (R' x') =
      z.m (R x) := by
  have hEq := ((hI X M z).2.2.2.2.2.2.1 (R x)).2.2.2.1 (R x + z.β b) ⟨b, rfl⟩
  have hκ : z.Cl (R x + z.β b) := by
    show 0 < z.m _
    rw [hEq.1]; exact hRs.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hsum := (hF.2.2.2.2.1 _ hRs' _ hκ).1
  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => hR' h)] at hsum
  rw [Finset.sum_filter, ← hEq.1, ← hsum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hcl' : z'.Cl (R' x') := hRs'.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
  have key : s.Clu (R' x') (R x + z.β b) ↔ par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_eq_add_beta_of_cluster₂ s hF hcl' h (hc x')
      have e1 : R (par x') = R x + z.β (b + (p : ℤ_[p]) ^ s.k • a - clu x') := by
        rw [cl_beta_sub, cl_beta_add]; linear_combination ha
      have hx : R x = R (par x') := hRs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (par x'))) ⟨_, e1⟩
      have hx' : par x' = x := (hR hx).symm
      refine ⟨hx', fun i => ⟨a i, ?_⟩⟩
      rw [hx'] at ha
      have e2 : z.β (clu x') = z.β (b + (p : ℤ_[p]) ^ s.k • a) := by
        rw [cl_beta_add]; linear_combination ha
      rw [cl_beta_inj hI z e2]
      simp [Pi.smul_apply, smul_eq_mul]
    · rintro ⟨hx, hd⟩
      choose d hd using hd
      have hb : b = clu x' + (p : ℤ_[p]) ^ s.k • (-d) := funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -(hd i)
      have h3 := cluster_add_beta_pow_smul s (hc x') (-d)
      rw [hx] at h3
      convert h3 using 1
      rw [hb, cl_beta_add]; ring
  simp only [key]
end St

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
