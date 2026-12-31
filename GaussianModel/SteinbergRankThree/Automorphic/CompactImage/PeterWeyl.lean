import GaussianModel.RankTwo.Automorphic.Covers.Characters
import GaussianModel.Foundations.Galois.CompactGroups.PeterWeyl

noncomputable section
namespace SteinbergRankThree.Analysis.Image
open Filter Topology Finset MeasureTheory Matrix Automorphic
open scoped Kronecker ComplexOrder Matrix.Norms.Operator
variable {G ι : Type} [Group G] [TopologicalSpace G] [Fintype ι] [DecidableEq ι] {d : ℕ} {f : G → ℂ}

section
variable (ρ : G →* Matrix ι ι ℂ) (c : Continuous ρ) (u : ∀ g, ρ g ∈ unitaryGroup ι ℂ) {M : Matrix ι ι ℂ}
include u

omit [TopologicalSpace G] in
theorem star_eq_inv (g) : star (ρ g) = ρ g⁻¹ := left_inv_eq_right_inv (u g).1 (by simp [← map_mul])

include c

theorem isChar_block (p : ι → Prop) [DecidablePred p] (z : ∀ g i j, p i → ¬p j → ρ g i j = 0) : ∃ d, IsChar d fun g => ∑ i : Subtype p, ρ g i i := by
  let σ : G →* Matrix (Subtype p) (Subtype p) ℂ := ⟨⟨fun g => (ρ g).toBlock p p, by simp⟩, fun g h => by
    dsimp only; rw [map_mul, toBlock_mul_eq_add p p p, show (ρ g).toBlock p (¬p ·) = 0 from ext fun i j => z g _ _ i.2 j.2]; simp⟩
  refine ⟨_, isChar_trace σ (c.matrix_submatrix _ _) fun g => mem_unitaryGroup_iff.2 ?_⟩
  rw [show star (σ g) = σ g⁻¹ from congr(toBlock $(star_eq_inv ρ u g) p p), ← map_mul, mul_inv_cancel, map_one]

theorem trace_hermitian (h : M.IsHermitian) (k : ∀ g, Commute M (ρ g)) : ∃ f : ℝ → G → ℂ, (∀ r, ∃ d, IsChar d (f r)) ∧
    ∀ g, (M * ρ g).trace = ∑ r ∈ univ.image h.eigenvalues, r * f r g := by
  let a := Unitary.conjStarAlgAut ℂ _ (star h.eigenvectorUnitary)
  have e : a M = _ := h.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨σ, s⟩ : ∃ σ : G →* Matrix ι ι ℂ, ⇑σ = fun g => a (ρ g) := ⟨⟨⟨fun g => a (ρ g), by simp⟩, by simp⟩, rfl⟩
  refine ⟨_, fun r => isChar_block σ (by simp only [s, a, Unitary.conjStarAlgAut_apply]; fun_prop)
    (fun g => by simp only [s, mem_unitaryGroup_iff, ← map_star, ← map_mul, (u g).2, map_one])
    (h.eigenvalues · = r) fun g i j x y => ?_, fun g => ?_⟩
  · have := congr($(((k g).map a).eq) i j)
    rw [e, diagonal_mul, mul_diagonal, mul_comm, mul_eq_mul_left_iff] at this
    rw [s]; exact this.resolve_left (by simpa [x] using Ne.symm y)
  calc _ = (a (M * ρ g)).trace := by rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle]; simp
    _ = _ := ?_
  rw [map_mul, e]
  refine (sum_image' _ fun i _ => ?_).symm
  rw [sum_subtype (p := (h.eigenvalues · = h.eigenvalues i)) (F := inferInstance) (filter ..) (by simp), Finset.mul_sum]
  exact sum_congr rfl fun j _ => by simp [j.2, s]

end

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant] [IsProbabilityMeasure μ]

end SteinbergRankThree.Analysis.Image
