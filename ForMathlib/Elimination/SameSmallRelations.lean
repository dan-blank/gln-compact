import ForMathlib.CommutativeAlgebra.Generators
import ForMathlib.Elimination.Variety.Noether
import ForMathlib.WittJet.Weight
import ForMathlib.Elimination.Variety.Perron
import ForMathlib.LinearAlgebra.BaseChange.Basic

open MvPolynomial Set

namespace Size

variable {R R' ι κ : Type*} [CommRing R] [CommRing R']

def SameRelations (g : ℕ) (S : Set (R × R')) : Prop :=
  ∀ a ∈ smallPolyValues g S, a.1 = 0 ↔ a.2 = 0

def pairs (x : ι → R) (x' : ι → R') : Set (R × R') := range fun i => (x i, x' i)

variable {σ : GrowthScale} {s g g' : ℕ} {S T : Set (R × R')}

section

omit [CommRing R] [CommRing R']

@[simp] theorem fst_image_pairs (x : ι → R) (x' : ι → R') : Prod.fst '' pairs x x' = range x := by
  simp [pairs, ← range_comp, Function.comp_def]

@[simp] theorem snd_image_pairs (x : ι → R) (x' : ι → R') : Prod.snd '' pairs x x' = range x' := by
  simp [pairs, ← range_comp, Function.comp_def]

end

theorem SameRelations.mono (h : SameRelations g' T) (hg : g ≤ g') (hS : S ⊆ T) :
    SameRelations g S :=
  fun a ha => h a (smallPolyValues_mono hg hS ha)

@[simp] theorem eval_pair (y : κ → R) (y' : κ → R') (P : MvPolynomial κ (R × R')) :
    eval (fun i ↦ (y i, y' i)) P = (eval₂ (.fst R R') y P, eval₂ (.snd R R') y' P) :=
  Prod.ext ((map_eval (.fst R R') ..).trans (eval_map ..))
    ((map_eval (.snd R R') ..).trans (eval_map ..))

end Size
