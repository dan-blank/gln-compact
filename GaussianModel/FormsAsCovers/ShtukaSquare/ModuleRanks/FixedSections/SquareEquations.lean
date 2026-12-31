import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.ArbitrarySquare
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SpanningSections
import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Models.Main
import GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.Equations

set_option maxHeartbeats 800000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal
open Grand.Variety (late ev od)
open scoped ENNReal FormsAsCovers.Blur.True

namespace Fixed
section
variable {R R₂ : Type} [Sections R] [Ring R₂] {k : ℕ} {P : Stencil R k} {y x : R → R₂} {𝓢 : Graded (ℚ × ℚ) R₂}

theorem mem_of_image {𝓡 : Graded ℚ R} {F : ℚ → ℚ × ℚ} {φ : R → R₂} (h : (fun p => (F p.1, φ p.2)) '' 𝓡.all ⊆ 𝓢.all) {t s} (m : s ∈ 𝓡.sec t) : φ s ∈ 𝓢.sec (F t) := h ⟨(t, s), m, rfl⟩

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A}

theorem fastSubsequence_poly {P : Pair L n} {f} (m : f ∈ P.poly) : ∀ᶠ j in Steady.fast, Steady.fastSubsequence j f ∈ P.poly := by
  obtain ⟨z, h, rfl⟩ := Pair.mem_poly.1 m
  exact (Steady.jump_mk fun _ => z).mono fun j e => Pair.mem_poly.2 ⟨_, fun i => h (j i), e.symm⟩

variable [NeZero (2 * frank n - 2)] (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n)

theorem side_mem (y) {t : ℚ} {s : M.X.Lim} (m : s ∈ sec M.X.Lim t) : (Q.square mem).side y s ∈ (Q.square mem).graded.sec (both y t 0) :=
  mem_of_image (F := fun t => both y t 0) (φ := fun s : M.X.Lim => (Q.square mem).side y s) (𝓡 := sections M.X.Lim) (Models.onto_subset (Q := Q) (mem := mem) (𝓡 := sections M.X.Lim) y le_rfl) m

theorem pair_eq (t : Fin 2 → ℚ) : ![t 0, t 1] = t := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

include mem in
theorem isProd : IsProd M.X Q.tower Q.y Q.x := ⟨Q.isSquare.x_emb, fun _ _ => rfl, fun {t _ _} a b => by
  have := Models.graded_mem (Q := Q) (mem := mem) ((Q.square mem).graded.mul_mem (side_mem Q mem true a) (side_mem Q mem false b))
  simp only [both, Bool.cond_true, Bool.cond_false, Prod.mk_add_mk, add_zero, zero_add, pair_eq] at this; exact this⟩

variable {Q mem} {ν : ℝ} {τ : ℚ} {𝓢 : Graded (ℚ × ℚ) (Q.square mem).R} {Φ : ℚ × ℚ → ℚ × ℚ → (Q.square mem).R → M.X.Lim} {k : ℕ} {P : Stencil M.X.Lim k}

end Fixed
end FormsAsCovers.Blur.ModuleRanks
