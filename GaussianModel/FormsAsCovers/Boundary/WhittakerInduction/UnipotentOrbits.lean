import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import Mathlib.MeasureTheory.Integral.Pi

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.𝔸 MeasureTheory Filter Topology Set Submodule
open Matrix hiding vec
open GaussianFoundations.Ideles (Adele arch)
variable {n j : ℕ} [HasField n] {Λ Λ' : Frame n j} {l v : AdelicVector n}

def shade (v : AdelicVector n) := fun a => arch (v a)

theorem Indep.shade_ne (h : Indep Λ) (i) : shade (Λ i) ≠ 0 := LinearIndependent.ne_zero i h

theorem Indep.ne_zero (h : Indep Λ) (i) : Λ i ≠ 0 := fun e => h.shade_ne i (by ext1; simp [e, shade])

@[fun_prop] theorem continuous_square : Continuous (square (n := n) (j := j)) := continuous_pi fun i => by
  change Continuous fun _ => dite _ _ _
  by_cases h : i.1 < j <;> simp only [h, ↓reduceDIte] <;> fun_prop

variable {X : Type} [TopologicalSpace X]

@[fun_prop] theorem continuous_comb {x : X → Fin n → 𝔸} {Λ : X → Frame n j} (a : Continuous x) (b : Continuous Λ) : Continuous fun t => comb (x t) (Λ t) :=
  ((continuous_adelicCoordinates_symm n).comp a).matrix_vecMul (continuous_square.comp b)

def unslide : ∀ {j}, (Fin j → Fin n → 𝔸) → Frame n (j + 1) → Frame n (j + 1)
  | 0, _, Λ => Λ
  | _ + 1, x, Λ => Fin.cons (Λ 0 - comb (x 0) (unslide (Fin.tail x) (Fin.tail Λ))) (unslide (Fin.tail x) (Fin.tail Λ))

@[fun_prop] theorem continuous_slide {x : X → Fin j → Fin n → 𝔸} {Λ : X → Frame n (j + 1)} (a : Continuous x) (b : Continuous Λ) :
    Continuous fun t => slide (x t) (Λ t) := by
  induction j with
  | zero => exact b
  | succ j h => exact .finCons (((continuous_apply 0).comp b).add (continuous_comb (by fun_prop) b.finTail)) (h a.finTail b.finTail)

@[fun_prop] theorem continuous_unslide {x : X → Fin j → Fin n → 𝔸} {Λ : X → Frame n (j + 1)} (a : Continuous x) (b : Continuous Λ) :
    Continuous fun t => unslide (x t) (Λ t) := by
  induction j with
  | zero => exact b
  | succ j h => exact .finCons (((continuous_apply 0).comp b).sub (continuous_comb (by fun_prop) (h a.finTail b.finTail))) (h a.finTail b.finTail)

variable {μ : Test (Fin n) ℂ} {K : Set (Frame n (j + 1))} {w w' : Frame n (j + 1) → ℂ}

end FormsAsCovers.Boundary
