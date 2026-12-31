import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.JointPlaces

namespace FormsAsCovers.Infinity.True

open Grand Grand.Limit Filter
open FormsAsCovers.Graph (IsChains)
open Limit.Build (HasOrder maj)

noncomputable section

variable {n : ℕ} {X : Type} [Divisors X] {c : X → Chain n} {υ u m : X → ℝ}

variable (c υ) in
inductive IsBasic : (X → ℝ) → Prop
  | unit (f : Test (Fin n) ℝ) : IsBasic fun p => (c p).G f
  | line (t : ℝ) : IsBasic (t • υ)
  | add {u v : X → ℝ} : IsBasic u → IsBasic v → IsBasic (u + v)
  | smul {u : X → ℝ} {t : ℝ} : 0 ≤ t → IsBasic u → IsBasic (t • u)
  | sup {u v : X → ℝ} : IsBasic u → IsBasic v → IsBasic (u ⊔ v)
  | limit {u : X → ℝ} (v : ℝ → X → ℝ) : (∀ ε > 0, IsBasic (v ε)) → (∀ ε > 0, ∀ p, |u p - v ε p| ≤ ε * majorant p) → IsBasic u

namespace IsBasic

theorem congr {v} (h : IsBasic c υ u) (e : ∀ p, v p = u p) : IsBasic c υ v := funext e ▸ h

theorem zero : IsBasic c υ 0 := by simpa using line (c := c) (υ := υ) 0

theorem of_limit (h : ∀ ε > 0, ∃ v, IsBasic c υ v ∧ ∀ p, |u p - v p| ≤ ε * m p) {M} (le : ∀ p, m p ≤ M * majorant p) : IsBasic c υ u := by
  choose! v a b using h
  refine .limit (fun ε => v (ε / (|M| + 1))) (fun _ _ => a _ (by positivity)) fun ε _ p => ?_
  have := majorant_pos p
  grw [b _ (by positivity), le p, ← mul_assoc]; gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; gcongr; linarith [le_abs_self M]

theorem polytope {Δ} (h : IsPolytope Δ) : IsBasic c υ fun p => Δ (c p).val := by
  obtain ⟨s, ne, rfl⟩ := h
  exact (Finset.sup'_induction (p := IsBasic c υ) ne (fun (φ : Exponent n) p => (c p).val φ) (fun _ a _ => a.sup) fun _ _ => .unit _).congr fun _ => by
    rw [Finset.sup'_apply]

variable [HasField n]

theorem convex (h : IsBasic c υ u) (k : IsChains c) (l : υ ∈ units X) : IsConvex u := by
  induction h with
  | unit f => exact .of_unit (k.unit f)
  | line t => exact .of_unit (Submodule.smul_mem _ t l)
  | add _ _ a b => exact Divisors.add_mem a b
  | smul p _ a => exact Divisors.smul_mem p a
  | sup _ _ a b => exact Divisors.sup_mem a b
  | limit v _ e a => exact Divisors.limit_mem fun ε p => ⟨_, a ε p, e ε p⟩

end IsBasic

variable [HasField n]

def Ground (X : Type) := X

end

end FormsAsCovers.Infinity.True
