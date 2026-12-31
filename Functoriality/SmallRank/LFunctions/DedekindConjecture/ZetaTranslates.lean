import Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
open Filter Topology
noncomputable section
namespace DedekindConjecture.ZetaTranslates

def zetaMulSubOne (s : ℂ) : ℂ := if s = 1 then 1 else (s - 1) * riemannZeta s

theorem zetaMulSubOne_of_ne {s : ℂ} (h : s ≠ 1) : zetaMulSubOne s = (s - 1) * riemannZeta s := if_neg h

variable {Y X : Type}

def W (F : Y → ℂ → ℂ) (G Q : ℂ → ℂ) : Prop := ∃ x₀ : ℝ, ∀ s : ℂ, x₀ < s.re → ∃ a, HasProd (fun v => F v s) a ∧ G s = Q s * a

def Off (Q : ℂ → ℂ) : Prop := ∀ s : ℂ, s.re ≠ 1 → Q s ≠ 0

theorem W.mul {F F' : Y → ℂ → ℂ} {G G' Q Q' : ℂ → ℂ} (h : W F G Q) (h' : W F' G' Q') :
    W (fun v s => F v s * F' v s) (fun s => G s * G' s) (fun s => Q s * Q' s) := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy⟩ := h'
  refine ⟨max x y, fun s hs => ?_⟩
  obtain ⟨a, ha, ea⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨b, hb, eb⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  exact ⟨a * b, ha.mul hb, by show G s * G' s = Q s * Q' s * (a * b); rw [ea, eb]; ring⟩

theorem W.congr {F : Y → ℂ → ℂ} {G G' Q Q' : ℂ → ℂ} (h : W F G Q) (e : ∀ s, G s = G' s) (e' : ∀ s, Q s = Q' s) :
    W F G' Q' := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, fun s hs => by simpa only [e, e'] using hx s hs⟩

theorem W.zeta {F : Y → ℂ → ℂ} (h : W F riemannZeta 1) : W F zetaMulSubOne fun s => s - 1 := by
  obtain ⟨x, hx⟩ := h
  refine ⟨max x 1, fun s hs => ?_⟩
  obtain ⟨a, ha, ea⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  have h1 : s ≠ 1 := fun e => by
    have := lt_of_le_of_lt (le_max_right x 1) hs
    simp [e] at this
  refine ⟨a, ha, ?_⟩
  rw [zetaMulSubOne_of_ne h1, ea]; simp

theorem Off.mul {Q Q' : ℂ → ℂ} (h : Off Q) (h' : Off Q') : Off fun s => Q s * Q' s :=
  fun s hs => mul_ne_zero (h s hs) (h' s hs)

end DedekindConjecture.ZetaTranslates
