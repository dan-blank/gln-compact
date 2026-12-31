import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.SingleGraphTest

namespace FormsAsCovers.Infinity.True.Single

open Tests Space Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch

variable {P ι : Type} {Y : Space P} {n : ℕ} {F : Setup Y} {E S S' : P → ℝ} {b : ℂ} {T : Sheaves P}

def Splits (A : ι → Norm.Atlas n F.toFibre) (E : P → ℝ) (b : ℂ) (S : P → ℝ) : Prop := ∀ᶠ r in 𝓝[>] 0, ∀ U, (∀ l : ℝ, IsWellInside F U (E - l • F.z)) →
  IsWellInside F U S ∨ ∃ C, IsConcaveAtInfinity F.toFibre C ∧ IsWellInside F U C ∧ ∀ p, 0 < C p → ∀ k, ∀ x ∈ (A k).Ω, (A k).At p x → r ≤ ‖detAt x - b‖

variable {A : ι → Norm.Atlas n F.toFibre}

theorem Splits.inf (h : Splits A E b S) (k : Splits A E b S') : Splits A E b (S ⊓ S') :=
  (h.and k).mono fun _ l U deep => (l.1 U deep).elim (fun on => (l.2 U deep).imp_left on.inf) .inr

end FormsAsCovers.Infinity.True.Single
