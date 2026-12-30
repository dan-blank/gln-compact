module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaForms.SiegelCone
import AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.FiniteFourierTransform

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃ TopologicalSpace

abbrev TotalIndex (g : ℕ) := BaseIndex g ⊕ Option (Fin g)

def totalOpen (g : ℕ) : Opens (TotalIndex g → ℂ) :=
  ⟨{x | (fun s => x (.inl s)) ∈ baseOpen g},
    (baseOpen g).isOpen.preimage (f := fun (x : TotalIndex g → ℂ) s => x (.inl s)) (by fun_prop)⟩

abbrev TotalRing (g : ℕ) := smoothRing (totalOpen g)

instance : IsDomain (TotalRing g) := by
  refine smoothRing.isDomain (fun x hx y hy a b ha hb hab => convex_setOf_siegel hx hy ha hb hab) ?_
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  exact ⟨Sum.elim (fun o => o.elim 0 t) 0, ht⟩

def baseToTotal (g : ℕ) : BaseRing g →ₐ[ℂ] TotalRing g :=
  smoothRing.pullback (fun x s => x (.inl s)) (by fun_prop) fun _ hx => hx

theorem baseToTotal_injective : Function.Injective (baseToTotal g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : TotalRing g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

end AbcNumberFields.ThetaHeights
