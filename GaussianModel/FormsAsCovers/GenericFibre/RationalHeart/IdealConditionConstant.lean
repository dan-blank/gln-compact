import GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.Main

noncomputable section
namespace FormsAsCovers.Hall.Angles.Ordinary

section
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing Filter Topology MeasureTheory FormsAsCovers.Hall.Angles.Regular

def idealBound (r : ℕ) : ℝ := max (exists_reference r).choose ‖ideal r‖

variable {r : ℕ} {𝒮 : Stock}

end

open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Hall.Angles.Regular FormsAsCovers.GenericFibreTheory.Rational

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}

end FormsAsCovers.Hall.Angles.Ordinary
