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

theorem exists_polynomial (p : IsPolytope D) {s} (m : s ∈ Y.𝒜 (D + (J + 1 : ℝ) • seg ψ)) :
    ∃ p : Y.Lim[X], p.natDegree ≤ J ∧ (∀ j, p.coeff j ∈ Y.𝒜 (D + seg ψ)) ∧ p.eval (Y.unit ψ) = s := by
  induction J generalizing s with
  | zero => exact ⟨C s, by simp, fun j => by cases j <;> simp_all, eval_C⟩
  | succ J ih =>
    obtain ⟨a, x, b, y, rfl⟩ := AddSubgroup.mem_sup.1 <| (Y.𝒜_exact (D := D + (J : ℝ) • seg ψ + Toric.lin ψ) (by fun_prop) ψ).2.ge <|
      Y.𝒜_mono (fun G => by simp [seg, add_mul]; grind) m
    obtain ⟨p, l, c, e⟩ := ih (mul_mem_𝒜 x (Y.unit_mem (φ := -ψ) fun _ => le_rfl) fun G => by simp [seg, add_mul]; grind)
    obtain ⟨q, l', c', rfl⟩ := ih (Y.𝒜_mono (fun G => by simp [seg, add_mul]; grind) y)
    refine ⟨p * X + q, natDegree_add_le_of_degree_le (natDegree_mul_le_of_le l natDegree_X_le) (by omega), fun j => ?_, by simp [e, mul_assoc, ← AddChar.map_add_eq_mul]⟩
    cases j <;> simp [c, c', add_mem]

theorem exists_monomial (p : IsPolytope D) {φ : E} (m : ∀ G : Val E, G φ ≤ D G + (J + 1) * seg ψ G) : ∃ j ≤ J, ∀ G : Val E, G (φ - j • ψ) ≤ D G + seg ψ G := by
  induction J generalizing φ with
  | zero => simpa using m
  | succ J ih =>
    obtain l | l := le_half (D := D + (J : ℝ) • seg ψ + Toric.lin ψ) (φ := ψ) (ψ := φ) (by fun_prop) fun G => (m G).trans (by simp [seg, add_mul]; grind)
    · obtain ⟨j, a, b⟩ := ih (φ := φ - ψ) fun G => by grw [map_sub, l G]; simp [seg, add_mul]; grind
      exact ⟨j + 1, by omega, by rwa [succ_nsmul', ← sub_sub]⟩
    · exact (ih fun G => (l G).trans (by simp [seg, add_mul]; grind)).imp fun _ => .imp_left Nat.le_succ_of_le

structure Matched [Algebra ℚ K] {β : Type} [Fintype β] (B : Subalgebra ℚ Y.Lim) (h h' : Val E → ℝ) (ψ : E) (s : β → Y.Lim) (n J R Z : ℕ) (ε : ℝ) where
  q : β → Y.Lim[X]
  deg (i) : (q i).natDegree ≤ J
  coef (i j) : (q i).coeff j ∈ Y.𝒜 (((n + 1 : ℕ) : ℝ) • h)
  val (i) : (q i).eval (Y.unit ψ) = s i
  M : Matching R ε (Z * J) fun i : Option β => i.elim (X - C (Y.unit ψ)) q
  small (b) : M.Λ b ∈ Y.𝒜 0 ∧ (M.σ b).natDegree ≤ ε * J ∧ ∀ j, (M.σ b).coeff j ∈ Y.𝒜 (ε • h')
  base (b) : M.Λ b ∈ B ∧ ∀ j, (M.σ b).coeff j ∈ B

structure IsGraph {β : Type} (B : Set Y.Lim) (h h' : Val E → ℝ) (ψ : E) (s : β → Y.Lim) (n J : ℕ) (η : ℝ) (Λ : Bool → Y.Lim)
    (𝒢 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)) : Prop where
  axis : ∀ m ≤ J, ∃ Z : Submodule (Values K)ᵐᵒᵖ (Bool → Y.Amb), Rk (Z ⊓ (LinearMap.proj true).ker) ⊥ ≤ .ofReal (η * (J * Y.vol h)) ∧
    ∀ g ∈ 𝒢, ∀ i, ∀ j ≤ m, ∀ ξ ∈ Y.Γ ((n : ℝ) • h), (fun b => (Λ b ^ (m - j) * Y.unit ψ ^ j * (s i * g b)) • ξ) ∈ Z
  onto {A W : Val E → ℝ} {t : ℝ} {𝒦 : Submodule (UltraPower K late)ᵐᵒᵖ (Bool → Y.Lim)} : IsPolytope A → IsPolytope W → 0 < t →
    A ≤ (n : ℝ) • h + (J : ℝ) • seg ψ → W + t • Y.H ≤ (n : ℝ) • h → (∀ φ ∈ Toric.points A, Y.unit φ ∈ B) →
    (∀ g ∈ 𝒢, (∀ b, g b ∈ B ∧ g b ∈ Y.𝒜 (A + η • (h' + (J : ℝ) • seg ψ))) → g ∈ 𝒦) →
    ∀ b, Rk (Y.Γ (A + W)) (gen Y (W + t • Y.H) (𝒦.map (.proj b))) ≤ .ofReal (η * (J * Y.vol h))

end FormsAsCovers.Sheaf.Ring
