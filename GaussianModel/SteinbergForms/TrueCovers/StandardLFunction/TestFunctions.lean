import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.AdelicMatrixComponents
import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.Continuation
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.UnitaryEulerProduct
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Characters
import GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Gaussians
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.BasicFunctions

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Filter Topology Analysis.Standard
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid coe_psi_add)
open scoped Classical SchwartzMap

variable [Rank] (S : Finset (Place F))

def lattice (N : ℕ) : AddSubgroup AdelicMatrices where
  carrier := {x | x ∈ order S ∧ ∀ v ∈ S, ∀ i j, ‖ev v (x i j)‖ ≤ ‖(N : v.adicCompletion F)‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' a b := ⟨add_mem a.1 b.1, fun v h i j => by
    rw [Matrix.add_apply, map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (a.2 v h i j) (b.2 v h i j))⟩

def base (N : ℕ) (γ : Inf → ℂ) (x : AdelicMatrices) : ℂ := if x ∈ lattice S N then γ (infinite x) else 0

def test (N : ℕ) (a : F) (γ : Inf → ℂ) (x : AdelicMatrices) : ℂ := base S N γ (x - 1) * psi (-((x - 1).trace * withArch 0 (algebraMap F _ a)))

variable {S} {N : ℕ} {a : F} {γ : Inf → ℂ} {Φ : AdelicMatrices → ℂ} {x y ξ : AdelicMatrices}

theorem mem_of_test (h : test S N a γ x ≠ 0) : x - 1 ∈ lattice S N := (ite_ne_right_iff.1 (left_ne_zero_of_mul h)).1

theorem Divides.mem (h : Divides N x) : x ∈ lattice S N :=
  ⟨mem_order.2 fun v _ => mem_whole.2 fun i j => integral_of_multiple (h i j) v, fun v _ => (h · · v)⟩

theorem lattice_congr (h : ∀ v i j, ev v (x i j) = ev v (y i j)) : x ∈ lattice S N ↔ y ∈ lattice S N :=
  and_congr (by simp only [mem_order, mem_whole, mat_apply, h]) (by simp only [h])

theorem base_add (h : y ∈ lattice S N) (z : infinite y = 0) (x) : base S N γ (x + y) = base S N γ x := by
  simp only [base, add_mem_cancel_right h, map_add, z, add_zero]

theorem isBruhat_base (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (base S N γ) := by
  obtain ⟨g, e⟩ := s
  refine Automorphic.Tate.Bruhat.of_slices z (fun y h i => mul_mem (natCast_mem ..) fun v => ?_)
    (fun y u h => ?_) fun y => ⟨if coords.symm y ∈ lattice S N then g else 0, fun u => ?_⟩
  · have h := (ite_ne_right_iff.1 h).1
    by_cases s : v ∈ S
    exacts [(h.2 v s i.1 i.2).trans (norm_nat_le ..), mem_whole.1 (mem_order.1 h.1 v s) i.1 i.2]
  · rw [map_add, base_add (y := coords.symm u) (Divides.mem fun i j => (h (i, j)).2) (funext fun i => norm_le_zero_iff.1 (h i).1)]
  · have : coords.symm (fun i => withArch (u i) (y i)) ∈ lattice S N ↔ coords.symm y ∈ lattice S N := lattice_congr (by simp)
    simp only [base, this, e]; split
    exacts [congrArg g (funext fun i => by simp [infinite_apply]), rfl]

theorem transform_test : transform (test S N a γ) ξ = transform (base S N γ) (ξ - withArch 0 (algebraMap F (Adele F) a) • 1) * psi ξ.trace := by
  rw [transform, transform, ← integral_add_right_eq_self _ 1, ← integral_mul_const]
  congr 1; ext x
  simp only [test, add_sub_cancel_right, mul_assoc, ← coe_psi_add, add_one_mul, mul_sub, mul_smul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  congr 3; ring

theorem IsRapid.shift (r : IsRapid Φ) (y) {u : AdelicMatrices → Adele F} (c : Continuous u) : IsRapid fun x => Φ (x - y) * psi (u x) :=
  have := r.continuous
  (Rapid.translate r (-coords y)).of_le (by fun_prop) zero_le_one fun _ => by simp [sub_eq_add_neg]

theorem isBruhat_test (z : N ≠ 0) (s : ∃ g : 𝓢(Inf, ℂ), ∀ u, γ u = g u) : IsBruhat (test S N a γ) := by
  have b := isBruhat_iff.1 (isBruhat_base (S := S) z s)
  rw [isBruhat_iff, funext (f := transform (test S N a γ)) fun _ => transform_test]
  exact ⟨b.1.shift 1 (u := fun x => -((x - 1).trace * withArch 0 (algebraMap F _ a))) ((continuous_sub_right 1).matrix_trace.mul_const _).neg,
    b.2.shift _ continuous_id.matrix_trace⟩

theorem psi_period (p : ∀ x, Φ (x + y) = Φ x) (z : transform Φ ξ ≠ 0) : psi (y * ξ).trace = 1 := by
  refine Circle.ext ((mul_eq_left₀ z).1 ?_)
  conv_rhs => rw [transform, ← integral_add_right_eq_self _ y]
  simp only [transform, p, add_mul, Matrix.trace_add, coe_psi_add, ← mul_assoc, integral_mul_const]

end SteinbergForms.Actual.Linear
