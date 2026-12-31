import GaussianModel.Arakelov.Lattices.StandardLattice
import GaussianModel.Arakelov.MatrixModules.LegsAndSites
import GaussianModel.Arakelov.Digits.AdmissibleNumbers
import GaussianModel.Arakelov.Digits.Denominators
import GaussianModel.Arakelov.MatrixModules.MatrixEntries

noncomputable section

namespace Arakelov.Lattice
open GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Places Filter Topology MeasureTheory
open AdditiveSheafSize (region total)
open RankTwoForms.Planes (Adm Width)
open scoped ENNReal
variable [Ground] {x : Tame} {D E : L.Div} {μ : AdditiveSheafSize} {S : Set L.Place}

def finitePlaces : Set L.Place := {v | order matrices.infty v ≤ 0}

abbrev AdditiveSheafSize.finite : AdditiveSheafSize := region finitePlaces 1

abbrev AdditiveSheafSize.infinite : AdditiveSheafSize := region finitePlacesᶜ 0

variable [Plain] {m : Legs τ Qbar}

theorem exists_mor {Z T} (h : m ∈ Legs.sized (matrices.SizeOn Z D) T) : ∃ E : L.Div, (∀ z ∈ Z, E.1 z ≤ D.1 z) ∧ (toMap (admissibleSiteAction.op m)).Mor 0 fun _ => E := by
  obtain ⟨n, l, f, -, k⟩ := Legs.exists_legs (P := fun _ : Unit => matrices.SizeOn Z D) fun _ => h
  obtain ⟨E, le, s, -⟩ := RankTwoForms.Planes.Entries.exists_size (k ()).1
  exact ⟨E, le, mor_admissibleSiteAction ((k ()).2 ▸ Legs.ofMatrix_mem l s)⟩

end Arakelov.Lattice
