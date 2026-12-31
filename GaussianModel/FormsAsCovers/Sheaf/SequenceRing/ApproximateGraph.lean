import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.LineSpan
import GaussianModel.FormsAsCovers.Sheaf.Pigeonhole.Defs

noncomputable section

namespace FormsAsCovers.Sheaf.Ring

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Polynomial Filter Topology
open Grand.Toric (seg)
open scoped ENNReal

section
variable {A : Type} [Ring A] {Λ x : A} {p : A[X]}

def scale (Λ : A) (p : A[X]) : A[X] := p.comp (monomial 1 Λ)

end

variable {K E κ : Type} [OpField K] [AddCommGroup E] [Module ℚ E] [Fintype κ] {d J Z n : ℕ} {Y : Variety K E d} {A D W h h' : Val E → ℝ} {ε : ℚ} {ψ : E}

theorem exists_monomial (p : IsPolytope D) {φ : E} (m : ∀ G : Val E, G φ ≤ D G + (J + 1) * seg ψ G) : ∃ j ≤ J, ∀ G : Val E, G (φ - j • ψ) ≤ D G + seg ψ G := by
  induction J generalizing φ with
  | zero => simpa using m
  | succ J ih =>
    obtain l | l := le_half (D := D + (J : ℝ) • seg ψ + Toric.lin ψ) (φ := ψ) (ψ := φ) (by fun_prop) fun G => (m G).trans (by simp [seg, add_mul]; grind)
    · obtain ⟨j, a, b⟩ := ih (φ := φ - ψ) fun G => by grw [map_sub, l G]; simp [seg, add_mul]; grind
      exact ⟨j + 1, by omega, by rwa [succ_nsmul', ← sub_sub]⟩
    · exact (ih fun G => (l G).trans (by simp [seg, add_mul]; grind)).imp fun _ => .imp_left Nat.le_succ_of_le

structure IsGraph {β : Type} (B : Set Y.Lim) (h h' : Val E → ℝ) (ψ : E) (s : β → Y.Lim) (n J : ℕ) (η : ℝ) (Λ : Bool → Y.Lim)
    (𝒢 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)) : Prop where
  axis : ∀ m ≤ J, ∃ Z : Submodule (Values K)ᵐᵒᵖ (Bool → Y.Amb), Rk (Z ⊓ (LinearMap.proj true).ker) ⊥ ≤ .ofReal (η * (J * Y.vol h)) ∧
    ∀ g ∈ 𝒢, ∀ i, ∀ j ≤ m, ∀ ξ ∈ Y.Γ ((n : ℝ) • h), (fun b => (Λ b ^ (m - j) * Y.unit ψ ^ j * (s i * g b)) • ξ) ∈ Z
  onto {A W : Val E → ℝ} {t : ℝ} {𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)} : IsPolytope A → IsPolytope W → 0 < t →
    A ≤ (n : ℝ) • h + (J : ℝ) • seg ψ → W + t • Y.H ≤ (n : ℝ) • h → (∀ φ ∈ Toric.points A, Y.unit φ ∈ B) →
    (∀ g ∈ 𝒢, (∀ b, g b ∈ B ∧ g b ∈ Y.𝒜 (A + η • (h' + (J : ℝ) • seg ψ))) → g ∈ 𝒦) →
    ∀ b, Rk (Y.Γ (A + W)) (gen Y (W + t • Y.H) (𝒦.map (.proj b))) ≤ .ofReal (η * (J * Y.vol h))

end FormsAsCovers.Sheaf.Ring
