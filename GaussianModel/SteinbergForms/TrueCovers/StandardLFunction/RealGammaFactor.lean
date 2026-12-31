import GaussianModel.SteinbergForms.TrueCovers.StandardLFunction.TwistPair
import GaussianModel.SteinbergForms.TrueCovers.Infinity.CayleyOnFactor
import GaussianModel.FiniteCovers.CuspForms.UnitaryCharacters

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles ComplexConjugate Analysis.Standard Cayley
open MeasureTheory hiding integral
open Automorphic.Tate (psi)
open mixedEmbedding (mixedSpace)
open SteinbergForms.Statement (HasExponents)
open scoped Classical

variable [Rank] [rational : Fact (Module.finrank ℚ F = 1)]

def line : ℝ ≃ₐ[ℝ] mixedSpace F :=
  .ofBijective (Algebra.ofId ..) (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 ((mixedEmbedding.finrank F).trans rational.1))

theorem line_apply (x) : line x = x • 1 := Algebra.algebraMap_eq_smul_one x

@[fun_prop] theorem continuous_line : Continuous line.symm := line.symm.toLinearMap.continuous_of_finiteDimensional

def toReal : Adele F →+* ℝ := line.symm.toRingHom.comp arch

def ofReal : ℝ →ₙ+* Adele F where
  toFun x := withArch (line x) 0
  map_zero' := Adele.ext (by simp) (by simp)
  map_add' _ _ := Adele.ext (by simp) (by simp)
  map_mul' _ _ := Adele.ext (by simp) (by simp)

@[simp] theorem line_toReal (z) : line (toReal z) = arch z := line.apply_symm_apply _
@[simp] theorem arch_ofReal (x) : arch (ofReal x) = line x := arch_withArch ..
@[simp] theorem ev_ofReal (v x) : ev v (ofReal x) = 0 := rfl

theorem psi_ofReal (x) : psi (ofReal x) = Real.fourierChar x := (Automorphic.Tate.psi_withArch _).trans <| by
  rw [line_apply, map_smul, ← map_one (mixedEmbedding F), Automorphic.Tate.tr_embedding, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, rational.1]; simp

theorem inorm_unit {z : Idele F} (h : ∀ v, ‖ev v z.1‖ = 1) : inorm z = |toReal z.1| := by
  rw [inorm_eq, ← line_toReal, line_apply, mixedEmbedding.norm_smul, rational.1]; simp [h]

def corner : Corner n ℝ AdelicMatrices where
  emb := ⟨⟨(·.map ofReal), fun _ _ => Matrix.map_mul⟩, Matrix.map_zero _ (map_zero _), Matrix.map_add _ (map_add _)⟩
  mat := toReal.mapMatrix
  mat_emb A := Matrix.ext fun i j => line.injective ((line_toReal _).trans (arch_ofReal _))
  mul_emb x A := Matrix.ext fun i j => show ∑ k, x i k * ofReal (A k j) = ofReal (∑ k, toReal (x i k) * A k j) from
    Adele.ext (by simp) (by simp)
  continuous_emb := continuous_id.matrix_map (continuous_withArch (continuous_algebraMap ℝ _) continuous_const)
  continuous_mat := continuous_id.matrix_map (continuous_line.comp continuous_arch)

theorem corner_apply (A i j) : corner.emb A i j = ofReal (A i j) := rfl
theorem trace_corner (A) : (corner.emb A).trace = ofReal A.trace := (map_sum ofReal A.diag _).symm
theorem det_corner (x) : (corner.mat x).det = toReal x.det := (RingHom.map_det ..).symm

variable {S : Finset (Place F)} {P Q : ℕ} {γ : Inf → ℂ} {φ : AdelicMatricesˣ → ℂ} {e : Fin n → ℂ} {s : ℂ}

def spread : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Inf :=
  ⟨⟨⟨fun A p => line (A p.1 p.2), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_smul line ..⟩,
    continuous_pi fun _ => (continuous_algebraMap ℝ _).comp (continuous_id.matrix_elem ..)⟩

theorem deep_corner (γ x A) : deep S P γ (x + corner.emb A) = deep S P 1 x * γ (infinite (x - 1) + spread A) := by
  have a : x - 1 + corner.emb A ∈ lattice S P ↔ x - 1 ∈ lattice S P := lattice_congr (by simp [corner_apply])
  have b : infinite (corner.emb A) = spread A := funext fun _ => arch_ofReal _
  have c (r z) : ofReal r * withArch 0 z = 0 := Adele.ext (by simp) (by simp)
  simp only [test, base, add_sub_right_comm, a, map_add, b, Matrix.trace_add, trace_corner, add_mul, c, add_zero, Pi.one_apply]
  split <;> ring

theorem cayleyAt_deep : cayleyAt corner.emb (deep S P γ) = deep S P (cayleyAt spread γ) := funext fun x => by
  have := deep_corner (S := S) (P := P) (cayleyAt spread γ) x 0
  simp only [map_zero, add_zero] at this
  simp only [this, cayleyAt, deep_corner, cayley_const_mul]

def gather (u : Inf) : Matrix (Fin n) (Fin n) ℝ := .of (fun i j => line.symm (u (i, j))) + 1

theorem continuous_gather : Continuous gather := .add_const (continuous_matrix fun i j => continuous_line.comp (continuous_apply (i, j))) _

theorem gather_infinite (x) : gather (infinite (x - 1)) = corner.mat x := by
  rw [show gather _ = corner.mat (x - 1) + 1 from rfl, map_sub, map_one, sub_add_cancel]

theorem mem_gather {x} (z : deep S P γ x ≠ 0) : corner.mat x ∈ gather '' tsupport γ :=
  ⟨_, subset_tsupport _ (ite_ne_right_iff.1 (left_ne_zero_of_mul z)).2, gather_infinite x⟩

structure IsCap (γ : Inf → ℂ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) γ
  compact : HasCompactSupport γ
  pos : ∀ A ∈ gather '' tsupport γ, 0 < A.det

namespace IsCap
variable (h : IsCap γ)
include h

theorem next : IsCap (cayleyAt spread γ) := ⟨contDiff_cayleyAt spread h.1, h.2.of_isClosed_subset (isClosed_tsupport _) (tsupport_cayleyAt spread),
  fun A m => h.3 A (Set.image_mono (tsupport_cayleyAt spread) m)⟩

theorem schwartz : ∃ g : SchwartzMap Inf ℂ, ∀ u, γ u = g u := ⟨h.2.toSchwartzMap h.1, fun _ => rfl⟩

open scoped Matrix.Norms.Operator in
theorem bump : corner.IsBump (deep S P γ) :=
  ⟨fun x => by simp only [deep_corner]; exact contDiff_const.mul (h.1.comp (contDiff_const.add (ContinuousLinearMap.contDiff (E := Matrix (Fin n) (Fin n) ℝ) spread))),
    _, h.2.image continuous_gather, fun A m => A.isUnit_iff_isUnit_det.2 (h.3 A m).ne'.isUnit, fun _ => mem_gather⟩

variable (l : IsLevel S P Q)
include l

theorem transform_next (ξ) : transform (deep S P (cayleyAt spread γ)) ξ = (-(2 * Real.pi * Complex.I)) ^ n * toReal ξ.det * transform (deep S P γ) ξ := by
  have i {γ} (h : IsCap γ) : Integrable fun x => deep S P γ x * psi (x * ξ).trace := coords.symm.toHomeomorph.measurableEmbedding.integrable_map_iff.2 <| by
    simpa only [sub_zero] using! Automorphic.Tate.Rapid.integrable ((l.balanced h.schwartz).1.rapid.shift 0 (continuous_mul_const ξ).matrix_trace)
  rw [← cayleyAt_deep, ← det_corner, ← inc_real (Matrix.det _)]
  refine corner.transform_cayleyAt (E := fun x => psi (x * ξ).trace) h.bump (fun x A => ?_) (i h) (cayleyAt_deep ▸ i h.next)
  rw [add_mul, Matrix.trace_add, Automorphic.Tate.coe_psi_add, Matrix.trace_mul_comm (corner.emb A), corner.mul_emb, trace_corner, psi_ofReal, Real.fourierChar_apply,
    Matrix.trace_mul_comm A]
  congr 2; simp; ring

theorem dual : ∃ c ≠ (0 : ℂ), ∀ φ s, ∫ g in core S, term (transform (deep S P (cayleyAt spread (cayleyAt spread γ)))) φ s g =
    c * ∫ g in core S, term (transform (deep S P γ)) φ (s + 2) g := by
  obtain ⟨a, far⟩ := l.exists_far
  have ne := Complex.ofReal_ne_zero.2 ((diag a).isUnit.map toReal).ne_zero
  refine ⟨((-(2 * Real.pi * Complex.I)) ^ n / toReal (diag a).1) ^ 2, pow_ne_zero _ (div_ne_zero (by simp) ne),
    fun φ s => .trans (setIntegral_congr_fun (isOpen_core S).measurableSet fun g c => ?_) (integral_const_mul ..)⟩
  rw [term, term, h.next.transform_next l, h.transform_next l]
  by_cases z : transform (deep S P γ) g = 0
  · simp only [z, mul_zero, zero_mul]
  have := congr($(inorm_unit (far γ g c z).1) ^ 2)
  rw [map_mul, inorm_diag, one_mul, sq_abs, Units.val_mul, map_mul, val_det] at this
  rw [add_right_comm, Complex.cpow_add _ 2 (mod_cast (size_pos g).ne'), Complex.cpow_two, ← Complex.ofReal_pow, show size g ^ 2 = _ from this,
    Complex.ofReal_pow, Complex.ofReal_mul]
  field_simp

end IsCap

end SteinbergForms.Actual.Linear
