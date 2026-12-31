import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.MatrixLieAlgebras.SubfieldComponents
import AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.CartanClosedSubgroup.LipschitzModuloKernel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology
open scoped Matrix

variable {p : ℕ} {K ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section
variable [NormedField K] {a x x' : Matrix ι ι K} {b y : Matrix κ κ K}

theorem HasLog.unique (h : HasLog p a x) (h' : HasLog p a x') : x = x' := tendsto_nhds_unique h h'

theorem HasLog.transpose (h : HasLog p a x) : HasLog p aᵀ xᵀ :=
  ((continuous_id.matrix_transpose.tendsto x).comp h).congr fun j => by simp

theorem Cartan.mulVec_mem (h : x ∈ Algebra.adjoin K {a}) {W : Submodule K (ι → K)} (hW : ∀ v ∈ W, a *ᵥ v ∈ W) :
    ∀ v ∈ W, x *ᵥ v ∈ W := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hW
  | algebraMap c => simp +contextual [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, W.smul_mem]
  | add x y _ _ hx hy => exact fun v hv => x.add_mulVec y v ▸ add_mem (hx v hv) (hy v hv)
  | mul x y _ _ hx hy => exact fun v hv => Matrix.mulVec_mulVec v x y ▸ hx _ (hy v hv)

def IsMatrixNearOne (a : Matrix ι ι K) : Prop := ∀ i j, ‖(a - 1) i j‖ ≤ 4⁻¹

end

variable [NontriviallyNormedField K] {a b x y : Matrix ι ι K}

variable [IsUltrametricDist K] [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

abbrev Cartan.normedRing : NormedRing (Matrix ι ι K) :=
  letI : NormedAddCommGroup (Matrix ι ι K) := Matrix.normedAddCommGroup
  { this, Matrix.instRing with
    norm_mul_le a b := (Matrix.norm_le_iff (by positivity)).2 fun i j =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
        norm_mul_le_of_le a.norm_entry_le_entrywise_sup_norm b.norm_entry_le_entrywise_sup_norm }

attribute [local instance] Cartan.normedRing

abbrev Cartan.normedAlgebra : NormedAlgebra ℚ_[p] (Matrix ι ι K) := ⟨fun c (a : ι → ι → K) => norm_smul_le c a⟩

theorem Cartan.isUltrametricDist : IsUltrametricDist (Matrix ι ι K) := inferInstanceAs (IsUltrametricDist (ι → ι → K))

theorem Cartan.completeSpace [CompleteSpace K] : @CompleteSpace (Matrix ι ι K) PseudoMetricSpace.toUniformSpace :=
  (inferInstance : CompleteSpace (ι → ι → K))

attribute [local instance] Cartan.normedAlgebra Cartan.isUltrametricDist Cartan.completeSpace

theorem isMatrixNearOne_iff : IsMatrixNearOne a ↔ ‖a - 1‖ ≤ 4⁻¹ := (Matrix.norm_le_iff (by norm_num)).symm

theorem eventually_isMatrixNearOne : ∀ᶠ a : Matrix ι ι K in 𝓝 1, IsMatrixNearOne a :=
  (eventually_norm_sub_lt (1 : Matrix ι ι K) (by norm_num)).mono fun _ h => isMatrixNearOne_iff.2 h.le

theorem hasLog_iff : HasLog p a x ↔ Cartan.HasTangent p (a ^ p ^ ·) x :=
  tendsto_congr fun j => by simpa using algebraMap_smul K ((p : ℚ_[p]) ^ j)⁻¹ (a ^ p ^ j - 1)

variable [CompleteSpace K]

theorem exists_hasLog (h : Tendsto (fun j => a ^ p ^ j) atTop (𝓝 1)) : ∃ x, HasLog p a x :=
  (Cartan.exists_hasTangent (a := a) h).imp fun _ => hasLog_iff.2

namespace IsMatrixNearOne
variable (ha : IsMatrixNearOne a)
include ha

variable (p) in
theorem hasLog : HasLog p a (Cartan.log p a) :=
  hasLog_iff.2 (Cartan.hasTangent_log p (by linarith [isMatrixNearOne_iff.1 ha]))

theorem mem_adjoin (h : HasLog p a x) : a ∈ Algebra.adjoin K {x} := by
  have closed := (Algebra.adjoin K {x}).toSubmodule.closed_of_finiteDimensional
  have mem : Cartan.log p a ∈ Algebra.adjoin K {x} := Algebra.subset_adjoin ((ha.hasLog p).unique h)
  exact Cartan.mem_of_log_mem p (isMatrixNearOne_iff.1 ha) (S := (Algebra.adjoin K {x}).restrictScalars ℚ_[p]) closed mem

theorem mulVec_mem (h : HasLog p a x) {W : Submodule K (ι → K)} : (∀ v ∈ W, x *ᵥ v ∈ W) → ∀ v ∈ W, a *ᵥ v ∈ W :=
  Cartan.mulVec_mem (ha.mem_adjoin h)

end IsMatrixNearOne

variable (p) in
theorem cartan : Cartan p := by
  intro G K ι m n _ _ _ _ _ _ _ _ _ _ _ _ _ ρ π γ x y c hρ hπ hx hy hc
  have : ProperSpace (Matrix n n ℚ_[p]) := inferInstanceAs (ProperSpace (n → n → ℚ_[p]))
  rw [← Fintype.linearCombination_apply, ← Submodule.mem_comap]
  refine mem_of_components_mem ℚ_[p] _ c fun l => ?_
  rw [Submodule.mem_comap, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  simp only [Submodule.mem_dualAnnihilator, Fintype.linearCombination_apply, algebraMap_smul]
  simp only [hasLog_iff, ← map_pow] at hx hy
  refine fun φ hφ => Cartan.map_sum_eq_zero (ρ := ρ) (π := π) hρ hπ
    ⟨φ.restrictScalars ℚ_[p], φ.continuous_of_finiteDimensional⟩
    (fun g hg => hφ _ (Submodule.subset_span ⟨g, hg, rfl⟩)) hx hy (Matrix.ext fun j k => ?_)
  simpa [Matrix.sum_apply, mul_comm (c _), mul_comm (l _), ← Algebra.smul_def (A := K)] using congrArg (l <| · j k) hc

end MainClauses.AnabelianReciprocity.ProP.Two
