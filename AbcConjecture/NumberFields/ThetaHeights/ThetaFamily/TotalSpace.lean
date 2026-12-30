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

theorem contDiffOn_levelMoment_total (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (r : ℂ) :
    ContDiffOn ℂ ∞ (fun x : TotalIndex g → ℂ =>
      levelMoment s M (baseMatrix fun t => x (.inl t)) (r • fun j => x (.inr (some j))) c) (totalOpen g) := by
  have hf : ContDiff ℂ ∞ (fun x : TotalIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M)) := by
    fun_prop
  have hm : Set.MapsTo (fun x : TotalIndex g → ℂ =>
      ((fun p => x (.inl (some p))), fun j => (r • fun j => x (.inr (some j))) j + ((c.2 j : ℕ) : ℂ) / M))
      (totalOpen g) {x | Siegel (siegelMatrix x.1)} := fun x hx => hx
  exact ((contDiffOn_thetaMoment s fun j => ((c.1 j : ℕ) : ℝ) / M).comp hf.contDiffOn hm).congr fun x _ => rfl

def fibreScale (g : ℕ) : TotalRing g := smoothRing.ofFunction (fun x => x (.inr none)) (by fun_prop)

def totalMoment (s : Multiset (Fin g)) (M : ℕ) (r : ℂ) (c : Characteristic g M) : TotalRing g :=
  smoothRing.ofFunction _ (contDiffOn_levelMoment_total s M c r)

def thetaCoordinate (M : ℕ) (c : Characteristic g M) : TotalRing g := fibreScale g * totalMoment 0 M 1 c

theorem baseToTotal_injective : Function.Injective (baseToTotal g) := by
  intro F G h
  refine Subtype.ext (funext fun y => ?_)
  exact congrArg (fun f : TotalRing g => f.1 ⟨Sum.elim y.1 0, y.2⟩) h

end AbcNumberFields.ThetaHeights
