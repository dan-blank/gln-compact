import GaussianModel.FormsAsCovers.PresentedModules.Heart.SectionSequences
import GaussianModel.FormsAsCovers.PresentedModules.Heart.Variety

noncomputable section
namespace FormsAsCovers.Language
open Filter Topology Function Grand Grand.Variety FormsAsCovers.Tests FormsAsCovers.Tests.Tower
open QuaternionForms (Rk)
open scoped ENNReal

variable {K P ι : Type} [GaussianFoundations.Laurent.OpField K] {d : ℕ} {T : Tower K d P} {D U V : P → ℝ}

theorem vol_le_add : U ∈ T.space.Convex → V ∈ T.space.Convex → T.vol U ≤ T.vol (U + V) := fun ⟨Q, u⟩ ⟨L, v⟩ =>
  le_of_tendsto_of_tendsto' (T.tendsto u) (T.tendsto (T.add u v)) fun n => by
    obtain ⟨φ, -, l⟩ := (T.polytope v n).exists_vertex 0
    refine le_of_eq_of_le ?_ (vol_mono _ (D := Q n + fun G => G φ) (add_le_add le_rfl l))
    rw [vol_eq _ (T.polytope u n), vol_eq _ ((T.polytope u n).add (isPolytope_unit φ)), Chow.of_add (T.polytope u n).toric (isToric_unit φ)]; simp

variable [Algebra ℚ K]

variable (T ι) in
abbrev large := Filtration.family fun _ : ι => T.whole

end FormsAsCovers.Language
