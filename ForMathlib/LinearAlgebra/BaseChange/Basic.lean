import ForMathlib.LinearAlgebra.Subspace.EchelonBasis

open Matrix Module

variable {K L ι κ : Type*} [Field K]

namespace Submodule

theorem comp_mem_span_image {R S κ : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : Set (κ → R)} {x : κ → R} (hx : x ∈ span R s) : f ∘ x ∈ span S ((f ∘ ·) '' s) :=
  let φ : (κ → R) →ₛₗ[f] κ → S :=
    { toFun := (f ∘ ·)
      map_add' := fun x y ↦ funext fun i ↦ map_add f (x i) (y i)
      map_smul' := fun c x ↦ funext fun i ↦ map_mul f c (x i) }
  image_span_subset_span φ s ⟨x, hx, rfl⟩

def piBaseChange (L : Type*) [CommRing L] [Algebra K L] (V : Submodule K (ι → K)) :
    Submodule L (ι → L) :=
  span L ((algebraMap K L ∘ ·) '' V)

noncomputable abbrev realSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  U.piBaseChange ℝ

section CommRing

variable [CommRing L] [Algebra K L] {V W : Submodule K (ι → K)} {w : ι → L}

theorem piBaseChange_le {W : Submodule L (ι → L)} :
    V.piBaseChange L ≤ W ↔ ∀ v ∈ V, algebraMap K L ∘ v ∈ W :=
  span_le.trans Set.image_subset_iff

theorem piBaseChange_span (S : Set (ι → K)) :
    (span K S).piBaseChange L = span L ((algebraMap K L ∘ ·) '' S) :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ comp_mem_span_image _)
    (span_mono (Set.image_mono subset_span))

@[simp] theorem piBaseChange_bot : (⊥ : Submodule K (ι → K)).piBaseChange L = ⊥ := by
  simpa using piBaseChange_span (L := L) (∅ : Set (ι → K))

theorem comp_mem_of_mem_piBaseChange (hw : w ∈ V.piBaseChange L) (φ : L →ₗ[K] K) : φ ∘ w ∈ V := by
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun L).1 hw
  convert V.sum_mem (t := .univ) fun (v : s) _ ↦ V.smul_mem (φ (c v)) (hs v.2)
  ext i
  simp [mul_comm (c _), mul_comm (φ _), ← Algebra.smul_def]

section Finite

variable [Finite ι]

theorem mem_piBaseChange_iff_forall_comp_mem :
    w ∈ V.piBaseChange L ↔ ∀ φ : L →ₗ[K] K, φ ∘ w ∈ V := by
  refine ⟨comp_mem_of_mem_piBaseChange, fun components ↦ ?_⟩
  obtain ⟨m, e, π, h⟩ := V.exists_isEchelonBasis
  have expansion : w = ∑ s, w (π s) • algebraMap K L ∘ e s :=
    funext fun i ↦ eval_apply_injective K <| LinearMap.ext fun φ ↦ by
      simpa [mul_comm (w _), mul_comm (φ _), ← Algebra.smul_def] using
        congrFun (h.eq_sum _ (components φ)) i
  rw [expansion]
  exact sum_smul_mem _ _ fun s _ ↦ subset_span ⟨_, h.mem s, rfl⟩

@[simp] theorem piBaseChange_top : (⊤ : Submodule K (ι → K)).piBaseChange L = ⊤ := by
  ext w
  simp [mem_piBaseChange_iff_forall_comp_mem]

end Finite

variable [Fintype ι]

end CommRing

end Submodule
