import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.NeumannSeries

open Filter Topology
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.ConjugationScalar
noncomputable section
variable {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
  {C : Type} [NormedField C] [IsUltrametricDist C] {ν : Type} [Fintype ν] [DecidableEq ν] {A : Type}

def EntriesNormLe₅ (G : Matrix ν ν C) (r : ℝ) : Prop := ∀ i j, ‖G i j‖ ≤ r

variable {G H : Matrix ν ν C} {r s : ℝ}
theorem EntriesNormLe₅.mul (h : EntriesNormLe₅ G r) (k : EntriesNormLe₅ H s) : EntriesNormLe₅ (G * H) (r * s) := fun i j =>
  norm_sum_le_of_le_ultrametric ((norm_nonneg _).trans (norm_mul_le_of_le (h i j) (k i j))) fun l _ => norm_mul_le_of_le (h i l) (k l j)
theorem EntriesNormLe₅.one : EntriesNormLe₅ (1 : Matrix ν ν C) 1 := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp

variable (R A) in
abbrev Ser : Type := lp (fun _ : List A => R) ⊤

theorem le_norm (x : Ser R A) (w) : ‖x w‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by simp) x w

instance : IsUltrametricDist (Ser R A) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => lp.norm_le_of_forall_le (by positivity) fun w =>
    norm_add_le_of_le_ultrametric₄ (le_max_of_le_left (le_norm x w)) (le_max_of_le_right (le_norm y w))

variable [CompleteSpace C] [DecidableEq A]

end
end ArtinSoluble.P.Phase.ConjugationScalar
