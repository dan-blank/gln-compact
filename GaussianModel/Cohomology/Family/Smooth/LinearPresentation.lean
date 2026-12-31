import GaussianModel.Cohomology.Family.Smooth.MatrixComplexes

noncomputable section
namespace GaussianCohomology.Family.Smooth
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Free GaussianCohomology.Angles
open AddMonoidAlgebra (single)
variable {r : ℕ} {R J ι κ μ : Type} [Ring R] [Fintype J] [Fintype κ] {a o : ℤ} {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ}

variable [Norm R] [Neumann R] [Fintype ι] [Fintype μ] {F : FormsAsCovers.Hall.Angles.RankFn ((space r).Mod R)} {A : Matrix ι κ (Pol R (Fin (r + 1)))} {Y : (space r).Mod R}

variable (F) in
theorem rank_cols (B : Matrix ι μ _) : F.r (biprod.lift (mat α β A) (mat α γ B)) ≤ F.r (mat α (Sum.elim β γ) (A.fromCols B)) := by
  have ex {ν : Type} [Fintype ν] (e : ν → κ ⊕ μ) : ∃ u, mat α (Sum.elim β γ) (A.fromCols B) ≫ u = mat α (fun t => Sum.elim β γ (e t)) ((A.fromCols B).submatrix id e) :=
    ⟨biproduct.lift fun t => biproduct.π _ (e t), fr_ext (by simp)⟩
  obtain ⟨u, a⟩ := ex .inl
  obtain ⟨v, b⟩ := ex .inr
  refine (congrArg F.r (biprod.hom_ext _ _ ?_ ?_)).trans_le (F.left _ (biprod.lift (X := fr r R β) (Y := fr r R γ) u v))
  · exact (biprod.lift_fst ..).trans ((Category.assoc ..).trans ((_ ≫= biprod.lift_fst ..).trans a)).symm
  · exact (biprod.lift_snd ..).trans ((Category.assoc ..).trans ((_ ≫= biprod.lift_snd ..).trans b)).symm

end GaussianCohomology.Family.Smooth
