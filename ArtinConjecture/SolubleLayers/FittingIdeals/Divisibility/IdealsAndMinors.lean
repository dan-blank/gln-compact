import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
namespace ArtinSoluble.R.Divides
open IsLocalRing Iwasawa
variable {A G : Type} [CommRing A] [CommGroup G] [TopologicalSpace G] {p : ℕ} [Fact p.Prime] [IsFiniteZpModule p G]

theorem exists_form {g : G} (hg : ¬ IsOfFinOrder g) : ∃ a : G →ₜ* Multiplicative ℤ_[p], a g ≠ 1 := by
  obtain ⟨n, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  obtain ⟨i, hi⟩ : ∃ i, (e g).2.toAdd i ≠ 0 := by
    by_contra! h
    have : g = (e g).1 := by rw [← he, e.eq_symm_apply]; exact Prod.ext rfl (funext h)
    exact hg (this ▸ (e g).1.2)
  exact ⟨⟨⟨⟨fun x => .ofAdd ((e x).2.toAdd i), by simp⟩, by simp⟩,
    continuous_ofAdd.comp ((continuous_apply i).comp (continuous_toAdd.comp e.continuous.snd))⟩, hi⟩

open Matrix Charts
variable {ι : Type} [Fintype ι] [DecidableEq ι]

end ArtinSoluble.R.Divides
