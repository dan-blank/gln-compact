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
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.TowerClasses.UltrafilterLimits

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 (Ctx Pt Tr)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Vt (eq_zero_of_transport_mul_eq_zero
  eqv_transport_map_iff₂ exists_left_inverse_transportFormMatrix form_transportLatticeMatrix_mulVec
  io_chi_ne_zero₂ transportFormMatrix transportLatticeMatrix₂ transport_map_injective₂
  transport_map_surjective₂)
open AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 (TransportPreservesMultiplicity)
open AbsoluteGrothendieck.L0 (chi)
variable {p : ℕ} [Fact p.Prime]

variable {X X1 : Ctx p} {M : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X} {M1 : AbsoluteGrothendieck.ClosedSurfaceClasses.L0.Mod X1} {z : Pt M} {z1 : Pt M1} (t : Tr z z1)

variable (hT : TransportPreservesMultiplicity p)
include hT

theorem crossedTowerClassLimits_map_iff (x : z.G.CC) : z1.Cl (t.map x) ↔ z.Cl x := by
  unfold Pt.Cl
  rw [(hT X X1 M M1 z z1 t x).1]

theorem eta_map_eq_matrix_mul {x : z.G.CC} (hx : z.Cl x) : z1.G.io (chi p t.y.σ) • Matrix.of (z1.eta (t.map x)) =
    transportLatticeMatrix₂ t * (Matrix.of (z.eta x)).map t.γ * (transportFormMatrix t)ᵀ := by
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, (hT X X1 M M1 z z1 t x).2 hx, Finset.sum_comm]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rfl

theorem classMatrix_map_eq_conj_transpose {x : z.G.CC} (hx : z.Cl x) :
    Matrix.of (z1.E (t.map x)) = transportFormMatrix t * (Matrix.of (z.E x)).map t.γ * (transportFormMatrix t)ᵀ := by
  ext j l
  apply mul_left_cancel₀ (io_chi_ne_zero₂ t)
  have h1 : ∀ i, z1.G.io (chi p t.y.σ) * z1.eta (t.map x) i l =
      ∑ k, (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (z.eta x i k)) i * transportFormMatrix t l k := fun i =>
    congrFun (congrFun (eta_map_eq_matrix_mul t hT hx) i) l
  have h2 : z1.G.io (chi p t.y.σ) * z1.E (t.map x) j l =
      ∑ k, z1.G.frm (z1.c j) (transportLatticeMatrix₂ t *ᵥ fun i => t.γ (z.eta x i k)) * transportFormMatrix t l k := by
    simp only [Pt.E, AbsoluteGrothendieck.L0.GaussField₂.frm, Finset.mul_sum, Finset.sum_mul, mul_left_comm (z1.G.io (chi p t.y.σ)), h1, mul_assoc]
    exact Finset.sum_comm
  rw [Matrix.of_apply, h2, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [form_transportLatticeMatrix_mulVec, mul_assoc]; rfl

theorem at_map_mulVec_iff {x : z.G.CC} (hx : z.Cl x) (y : Fin (M.d + 1) → z.G.CC) :
    z1.BlockHasPointAt (t.map x) (transportFormMatrix t *ᵥ fun j => t.γ (y j)) ↔ z.BlockHasPointAt x y := by
  have hE := classMatrix_map_eq_conj_transpose t hT hx
  refine and_congr (not_congr ⟨fun h => eq_zero_of_transport_mul_eq_zero t (Matrix.of (z.eta x)) ?_, fun h => ?_⟩) ⟨fun h k => ?_, fun h l => ?_⟩
  · rw [← eta_map_eq_matrix_mul t hT hx, h]
    exact smul_zero _
  · have := eta_map_eq_matrix_mul t hT hx
    rw [h, show (Matrix.of (0 : Fin M.h → Fin (M.d + 1) → z.G.CC)).map t.γ = 0 from Matrix.map_zero _ (map_zero _),
      Matrix.mul_zero, Matrix.zero_mul] at this
    exact (smul_eq_zero.1 this).resolve_left (io_chi_ne_zero₂ t)
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
    choose la hla using h
    have e1 : Matrix.of (z1.E (t.map x)) = vecMulVec (transportFormMatrix t *ᵥ fun j => t.γ (y j)) la :=
      Matrix.ext fun j l => (hla l j).trans (mul_comm _ _)
    have e2 := congrArg (fun m => N' * m * N'ᵀ) (hE.symm.trans e1)
    simp only [← Matrix.mul_assoc, h1, Matrix.one_mul] at e2
    rw [Matrix.mul_assoc, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.mul_one, Matrix.mul_vecMulVec,
      Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.vecMulVec_mul] at e2
    refine ⟨t.γ.symm ((la ᵥ* N'ᵀ) k), fun j => t.γ.injective ?_⟩
    rw [map_mul, RingEquiv.apply_symm_apply, mul_comm]
    exact congrFun (congrFun e2 j) k
  · choose la hla using h
    have e1 : (Matrix.of (z.E x)).map t.γ = vecMulVec (fun j => t.γ (y j)) fun k => t.γ (la k) :=
      Matrix.ext fun j l => by rw [Matrix.map_apply, Matrix.of_apply, hla, map_mul, mul_comm]; rfl
    rw [e1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at hE
    exact ⟨_, fun j => (congrFun (congrFun hE j) l).trans (mul_comm _ _)⟩

theorem visible_mulVec_of_visible {y : Fin (M.d + 1) → z.G.CC} (hy : z.IsVisiblePoint₂ y) : z1.IsVisiblePoint₂ (transportFormMatrix t *ᵥ fun j => t.γ (y j)) := by
  classical
  obtain ⟨h0, XX, hX, hne⟩ := hy
  refine ⟨fun h => h0 ?_, XX.image t.map, ⟨fun x hx => ?_, fun x hx x' hx' e => ?_, fun x hx => ?_⟩, fun h => hne ?_⟩
  · obtain ⟨N', h1⟩ := exists_left_inverse_transportFormMatrix t
    have := congrArg (N' *ᵥ ·) h
    simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact funext fun j => (map_eq_zero t.γ).1 (congrFun this j)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact (crossedTowerClassLimits_map_iff t hT u).2 (hX.1 u hu)
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hx'
    rw [hX.2.1 u hu u' hu' ((eqv_transport_map_iff₂ t _ _).1 e)]
  · obtain ⟨u, rfl⟩ := transport_map_surjective₂ t x
    obtain ⟨u0, h1, h2⟩ := hX.2.2 u ((crossedTowerClassLimits_map_iff t hT u).1 hx)
    exact ⟨_, Finset.mem_image_of_mem _ h1, (eqv_transport_map_iff₂ t _ _).2 h2⟩
  · refine eq_zero_of_transport_mul_eq_zero t (Matrix.of (z.etaAt XX y)) (Matrix.ext fun i l => ?_)
    have h1 := congrArg (z1.G.io (chi p t.y.σ) * ·) (congrFun (congrFun h i) l)
    simp only [Pi.zero_apply, mul_zero, Pt.etaAt, Finset.sum_filter] at h1
    rw [Finset.sum_image fun a _ b _ e => transport_map_injective₂ t e, Finset.mul_sum] at h1
    have h2 : (Matrix.of (z.etaAt XX y)).map t.γ =
        ∑ x ∈ XX, (if z.BlockHasPointAt x y then (z.m x : z1.G.CC) else 0) • (Matrix.of (z.eta x)).map t.γ := by
      ext i k
      simp only [Matrix.map_apply, Matrix.of_apply, Pt.etaAt, Finset.sum_filter, map_sum, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    rw [h2, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.zero_apply]
    refine (Finset.sum_congr rfl fun x hx => ?_).trans h1
    rw [Matrix.mul_smul, Matrix.smul_mul, ← eta_map_eq_matrix_mul t hT (hX.1 x hx), (hT X X1 M M1 z z1 t x).1]
    by_cases hc : z.BlockHasPointAt x y
    · rw [if_pos hc, if_pos ((at_map_mulVec_iff t hT (hX.1 x hx) y).2 hc)]
      simp [mul_left_comm]
    · rw [if_neg hc, if_neg (mt (at_map_mulVec_iff t hT (hX.1 x hx) y).1 hc)]
      simp

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Vt
