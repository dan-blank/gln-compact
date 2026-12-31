import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.ClassProduct
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Tiling
import GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.SectionRing

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Half Lam Set Filter MeasureTheory Function

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {V : Type} [MulAction Γ V] {α β Λ : Type*} [AddCommGroup Λ] {p : Polarisation P Γ}

variable (Γ) in
structure IsColour (c : H → V → α) : Prop where
  smul (γ : Γ) (g v) : c (γ • g) (γ • v) = c g v
  step (v) : IsStep (c · v)

omit [Datum] in
theorem IsColour.map {c : H → V → α} (h : IsColour Γ c) (f : α → β) : IsColour Γ fun g v => f (c g v) :=
  ⟨by simp [h.smul], fun v => (h.step v).map f⟩

omit [Datum] in
theorem IsColour.prod {c : H → V → α} {d : H → V → β} (h : IsColour Γ c) (k : IsColour Γ d) : IsColour Γ fun g v => (c g v, d g v) :=
  ⟨by simp [h.smul, k.smul], fun v => (h.step v).map₂ (k.step v) Prod.mk⟩

variable (M : Mesh P Γ V) [IsLamination P Γ H]

structure Form.IsLocal {wt : verticalFunctions P Γ H →+ Λ} (B : Form wt) (ι : Line.tame H p →+ Λ) (A : Set (H × P)) : Prop where
  wt (δ : verticalFunctions P Γ H) (t) : wt δ = ι ⟨vert Γ δ, t⟩
  support {δ : verticalFunctions P Γ H} : 0 ≤ δ.1 → (∀ p ∈ A, δ.1 p.1 p.2 = 0) → B.map δ = 0
  apart {δ : Fin 5 → verticalFunctions P Γ H} : (∀ i, 0 ≤ (δ i).1) → (∀ g z, ∃ i, (δ i).1 g z = 0) → B.weight id δ = 0
  trivial {a b c : verticalFunctions P Γ H} {ν : Line.tame H p} (s t) : 0 ≤ a.1 → 0 ≤ b.1 → 0 ≤ c.1 →
    ν.1.TrivialOn p {p | 0 < a.1 p.1 p.2 ∧ 0 < b.1 p.1 p.2 ∧ 0 < c.1 p.1 p.2} → B.map a (ι ⟨vert Γ b, s⟩) (ι ⟨vert Γ c, t⟩) (ι ν) = 0
  trivial₁ {a : verticalFunctions P Γ H} {ν : Line.tame H p} : 0 ≤ a.1 → ν.1.TrivialOn p {p | 0 < a.1 p.1 p.2} → B.map a (ι ν) = 0

namespace Form.IsLocal

variable {wt : verticalFunctions P Γ H →+ Λ} {B : Form wt} {ι : Line.tame H p →+ Λ} {A : Set (H × P)} (h : B.IsLocal ι A) {T : Tiling Γ H V}
include h

theorem congr {δ ε : verticalFunctions P Γ H} (e : ∀ x ∈ A, δ.1 x.1 x.2 = ε.1 x.1 x.2) : B.map δ = B.map ε := by
  have a := h.support (δ := δ - δ ⊓ ε) (fun _ _ => sub_nonneg.2 inf_le_left) fun x m => by simp [e x m]
  have b := h.support (δ := ε - δ ⊓ ε) (fun _ _ => sub_nonneg.2 inf_le_right) fun x m => by simp [e x m]
  rw [map_sub, sub_eq_zero] at a b; rw [a, b]

end Form.IsLocal

end SteinbergRankThree.Bundles.Number
