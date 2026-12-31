import GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import GaussianModel.SteinbergRankThree.Labels.GroundFields
import GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.HardSubspaces

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.HardSubspace₂ Filter
open RankTwoForms.Hybrid (Strong)

namespace Constants.Small
variable {L K : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem moved_emb [Ranked L] [Ranked K] (e : Emb L K) (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved (e X) g = moved X g := by
  simp only [moved, ← e.map_right, ← e.map_map, e.excess_hom_eq]

theorem separating_of_moved [Ranked L] [Ranked K] {P : Class L} {Q : Class K} (sep : Separating P)
    (f : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → ∃ Y, Q Y ∧ ∀ (κ : Type) [Finite κ] g, moved (κ := κ) Y g = moved X g) : Separating Q := by
  obtain ⟨c, p, sep⟩ := sep
  refine ⟨c, p, fun J ε q => (sep J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, y, e⟩ := f X x
  exact ⟨Y, y, by simpa only [e] using h⟩

theorem separating_emb [Ranked L] [Ranked K] {P : Class L} (sep : Separating P) (e : Emb L K) : Separating (⊤ : Class K) :=
  separating_of_moved sep fun X _ => ⟨e X, trivial, fun _ _ => moved_emb e X⟩

theorem separating_lin [Tensor L] [Complete L] {F : SubField L} (sep : Separating F.toClass) : Separating (⊤ : Class F.lin) :=
  separating_of_moved sep fun X x => by
    obtain ⟨Y, rfl⟩ := F.exists_incl x
    exact ⟨Y, trivial, fun _ _ g => (moved_emb F.incl.toEmb Y g).symm⟩

end Constants.Small

open Constants.Small

end SteinbergRankThree
