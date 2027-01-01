import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.EulerProducts
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.ExponentBound.Hypotheses
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import GaussianModel.TensorProducts.FibreProductData
import GaussianModel.AllRanks.Limit.DivisorSizes
import GaussianModel.TensorProducts.FibreProduct.Rational
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import GaussianModel.TensorProducts.CutsAndConvexity.Rules
import GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SmithLocalSublattices
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import GaussianModel.AllRanks.Zeros.AdelicLatticeMatrix
import GaussianModel.TensorProducts.Cycles.Rules
import GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices
import GaussianModel.FormsAsCovers.SheafTests.CuspForms.SublatticeValues
import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedLatticeDuration
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Theta
import GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.FarCycleUnitDivisor
import Mathlib.GroupTheory.Archimedean
import Mathlib.Geometry.Manifold.PartitionOfUnity
import GaussianModel.AllRanks.Zeros.SparseCounting
import GaussianModel.AllRanks.CuspForms.Whittaker.Iwasawa
import GaussianModel.FormsAsCovers.Boundary.Whittaker.PiatetskiShapiroShalika
import GaussianModel.Ramanujan.Automorphic.Generic.Main
import GaussianModel.Ramanujan.BaseChange.Whittaker.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Unit
import GaussianModel.AllRanks.TestFunctions.Cutoff
import Mathlib.NumberTheory.Bertrand
import GaussianModel.AllRanks.LabelsAndSlopes.LatticeIntegrals
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.IntegralLattice
import GaussianModel.TensorProducts.Zeros.Lemmas
import GaussianModel.TensorProducts.Zeros.CharactersAndTwists
import GaussianModel.AllRanks.HodgeSign.Defs
import GaussianModel.AllRanks.Defs.Shtukas
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.Defs
import GaussianModel.AllRanks.Limit.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Algebra.Order.BigOperators.Expect
import GaussianModel.AllRanks.HodgeSign.Main02
import GaussianModel.FormsAsCovers.FibrePowers.Dimension.Projection
import GaussianModel.TensorProducts.FibreProduct.Transfer.SiegelLemma
import GaussianModel.TensorProducts.FibreProduct.Transfer.Null
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Defs
import GaussianModel.AllRanks.ModeratePlaces.NumberFieldShtukas
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.JointPlaces
import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.ModeratePlaces
import GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.Main
import GaussianModel.FormsAsCovers.FibrePowers.Shtuka.Main
import GaussianModel.FormsAsCovers.ShtukaGraph.Main
import GaussianModel.TensorProducts.FibreProduct.ToricInequalities.ClosedCondition
import GaussianModel.Ramanujan.Main

noncomputable section

namespace FormsAsCovers.Summit.Tempered.Quarter

open NumberField Module Complex ComplexConjugate Filter Topology Finset
open GaussianFoundations.Ideles (Place)
open GaussianTensorProducts (place)
open GaussianTensorProducts.Zeros (algebra)
open scoped Classical

variable {E : Type} [Field E] [NumberField E] {A : Invariants} {a b : Place E → ℂ} {ρ : ℂ} {x y : Prop}

variable (ρ x a) in
structure Factor : Prop where
  bound : a =O[cofinite] fun _ => (1 : ℝ)
  eq : ∃ F P, Hol F ∧ Hol P ∧ P ρ ≠ 0 ∧ (x → F ρ = 0) ∧ ∀ s : ℂ, 1 < s.re → ∃ z, HasSum (fun v => a v / (PlaceNorm₄ v : ℂ) ^ s) z ∧ F s = P s * exp z

theorem Factor.add (h : Factor a ρ x) (k : Factor b ρ False) : Factor (a + b) ρ x := by
  obtain ⟨⟨F, P, dF, dP, ne, zero, e⟩, G, R, dG, dR, ne', -, e'⟩ := And.intro h.2 k.2
  refine ⟨h.1.add k.1, F * G, P * R, fun s l => (dF s l).mul (dG s l), fun s l => (dP s l).mul (dR s l), mul_ne_zero ne ne', fun z => by simp [zero z], fun s l => ?_⟩
  obtain ⟨⟨_, a, e⟩, _, b, e'⟩ := And.intro (e s l) (e' s l)
  exact ⟨_, (a.add b).congr_fun fun _ => add_div .., by simp only [Pi.mul_apply, e, e', exp_add]; ring⟩

theorem factor_thin (bound : a =O[cofinite] fun _ => (1 : ℝ)) (zero : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → a v = 0) : Factor a ρ False :=
  let ⟨_, l⟩ := ((Asymptotics.isBigO_one_iff ℝ).1 bound).bddAbove_range_of_cofinite
  let ⟨H, d, e⟩ := exists_thin (fun v => l ⟨v, rfl⟩) zero
  ⟨bound, (exp <| H ·), 1, fun s l => (d s l).cexp, fun _ _ => differentiableAt_const 1, one_ne_zero, nofun, fun s l => ⟨_, e s l, by simp⟩⟩

theorem Factor.congr (h : Factor a ρ x) (bound : b =O[cofinite] fun _ => (1 : ℝ)) (e : ∀ᶠ v in cofinite, (PlaceNorm₄ v).Prime → b v = a v) : Factor b ρ x := by
  simpa using h.add (factor_thin (a := b - a) (bound.sub h.1) (by simpa only [Pi.sub_apply, sub_eq_zero]))

theorem factor_sum {ι : Type} (l : Multiset ι) {a : ι → Place E → ℂ} (h : ∀ i, Factor (a i) ρ False) : Factor (l.map a).sum ρ False :=
  Multiset.sum_induction (Factor · ρ False) _ (fun _ _ => .add) (factor_thin (Asymptotics.isBigO_zero ..) (by simp)) (by simp [h])

theorem Factor.sum {ι : Type} {l : Multiset ι} {a : ι → Place E → ℂ} {i} (k : Factor (a i) ρ x) (m : i ∈ l) (h : ∀ i, Factor (a i) ρ False) : Factor (l.map a).sum ρ x :=
  Multiset.sum_map_erase (f := a) m ▸ k.add (factor_sum _ h)

end FormsAsCovers.Summit.Tempered.Quarter
