import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.ConditionFamily

noncomputable section

namespace FormsAsCovers.Shear.Lines
open CategoryTheory Limits Finset Real Filter Topology RamanujanBound RamanujanBound.Axes RamanujanBound.Lines RamanujanBound.Slicing
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] (S : Stable (Val R))

variable (r) in
abbrev Whole := Part S (univ : Finset (Fin r))

def rowPerm (s : Equiv.Perm (Fin r)) (a) (X : (lines r).Large R) : rowAt a (((perm s).push R).obj X) ≅ rowAt (a ∘ s.symm) X :=
  rowPush (perm s) rfl X

theorem along_perm (s : Equiv.Perm (Fin r)) {X} (h : along S univ X) : along S univ (((perm s).push R).obj X) :=
  ⟨fun a => S.P.prop_of_iso (rowPerm s a X).symm (h.1 _), by simp⟩

abbrev permute (s : Equiv.Perm (Fin r)) : Whole r S ⥤ Whole r S := (along S univ).lift ((along S univ).ι ⋙ (perm s).push R) fun E => along_perm S s E.2

instance (s : Equiv.Perm (Fin r)) : (permute S s).IsEquivalence where
  essSurj := ⟨fun E => ⟨(permute S s.symm).obj E, ⟨ObjectProperty.isoMk _ ((permCancel R s.symm).app E.obj)⟩⟩⟩

variable {S} {z : ℍ} {X : (lines r).Large R} {θ : ℝ}

end FormsAsCovers.Shear.Lines
