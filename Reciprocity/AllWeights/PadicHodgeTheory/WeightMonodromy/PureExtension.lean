import Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.BlockTriangularMatrices
import Reciprocity.AllWeights.GaloisRepresentations.WeightMonodromy.PurePairs

noncomputable section

open Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace Extension

open Polynomial Module Module.End ReciprocityAllWeights.WeightMonodromy₂

variable {k n : Type} [Field k] [Fintype n] [DecidableEq n] {μ : n → ℕ} {A B : Matrix n n k} {S T : Set k} {v : n → k}

def part (A : Matrix n n k) (S : Set k) : Submodule k (n → k) := ⨆ α ∈ S, maxGenEigenspace A.mulVecLin α

theorem mul_kills_right {q : k[X]} (p : k[X]) (h : aeval A q *ᵥ v = 0) : aeval A (p * q) *ᵥ v = 0 := by
  rw [map_mul, ← mulVec_mulVec, h, mulVec_zero]

theorem mul_kills_left {p : k[X]} (q : k[X]) (h : aeval A p *ᵥ v = 0) : aeval A (p * q) *ᵥ v = 0 := by
  rw [mul_comm]; exact mul_kills_right q h

theorem roots_mul_mem {p q : k[X]} (hp : ∀ α, p.IsRoot α → α ∈ S) (hq : ∀ α, q.IsRoot α → α ∈ S) : ∀ α, (p * q).IsRoot α → α ∈ S :=
  fun α h => (root_or_root_of_root_mul h).elim (hp α) (hq α)

theorem exists_poly (h : v ∈ part A S) : ∃ p : k[X], (∀ α, p.IsRoot α → α ∈ S) ∧ aeval A p *ᵥ v = 0 := by
  let W : Submodule k (n → k) :=
    { carrier := {v | ∃ p : k[X], (∀ α, p.IsRoot α → α ∈ S) ∧ aeval A p *ᵥ v = 0}
      add_mem' := by
        rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
        exact ⟨p * q, roots_mul_mem hp hq, by rw [mulVec_add, mul_kills_left q ha, mul_kills_right p hb, add_zero]⟩
      zero_mem' := ⟨1, fun α h => by simp at h, mulVec_zero _⟩
      smul_mem' := by
        rintro c a ⟨p, hp, ha⟩
        exact ⟨p, hp, by rw [mulVec_smul, ha, smul_zero]⟩ }
  refine (show part A S ≤ W from iSup₂_le fun α hα u hu => ?_) h
  obtain ⟨j, hj⟩ := mem_iff.1 hu
  refine ⟨(X - C α) ^ j, fun β hβ => ?_, ?_⟩
  · rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_C] at hβ
    rw [sub_eq_zero.1 (eq_zero_of_pow_eq_zero hβ)]
    exact hα
  · rw [map_pow, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact hj

theorem part_iUnion {ι : Type} (s : ι → Set k) : part A (⋃ i, s i) = ⨆ i, part A (s i) := iSup_iUnion _ _

theorem finrank_max (α : k) : finrank k (maxGenEigenspace A.mulVecLin α) = A.charpoly.rootMultiplicity α := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

theorem part_inter_roots : part A S = part A (S ∩ {α | A.charpoly.IsRoot α}) := by
  refine le_antisymm (iSup₂_le fun α hα => ?_) (biSup_mono fun α hα => hα.1)
  by_cases h : A.charpoly.IsRoot α
  · exact le_iSup₂_of_le (f := fun α (_ : α ∈ S ∩ {α | A.charpoly.IsRoot α}) => maxGenEigenspace A.mulVecLin α) α ⟨hα, h⟩ le_rfl
  · rw [Submodule.finrank_eq_zero.1 ((finrank_max α).trans (rootMultiplicity_eq_zero h))]
    exact bot_le

variable [IsAlgClosed k]

theorem eq_zero_of_kills {p q : k[X]} (d : Disjoint S T) (hp : ∀ α, p.IsRoot α → α ∈ S) (hq : ∀ α, q.IsRoot α → α ∈ T)
    (a : aeval A p *ᵥ v = 0) (b : aeval A q *ᵥ v = 0) : v = 0 := by
  obtain ⟨x, y, e⟩ : IsCoprime p q := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k p q).2 fun α => by
    by_contra! h
    exact Set.disjoint_left.1 d (hp α (by simpa using h.1)) (hq α (by simpa using h.2))
  have : aeval A (x * p + y * q) *ᵥ v = 0 := by rw [map_add, add_mulVec, mul_kills_right x a, mul_kills_right y b, add_zero]
  rwa [e, map_one, one_mulVec] at this

theorem part_inf (d : Disjoint S T) : part A S ⊓ part A T = ⊥ := by
  refine bot_unique fun v hv => ?_
  obtain ⟨p, hp, a⟩ := exists_poly hv.1
  obtain ⟨q, hq, b⟩ := exists_poly hv.2
  exact eq_zero_of_kills d hp hq a b

end Extension

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
