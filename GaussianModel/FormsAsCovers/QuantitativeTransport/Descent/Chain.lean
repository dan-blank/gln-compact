import GaussianModel.FormsAsCovers.QuantitativeTransport.Descent.Sector

noncomputable section
namespace FormsAsCovers.Rate.Fast
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {P : Pencil D} {E F N X Q : D} {θ φ γ : ℝ} {Z : ℕ → D} {j y z : ℕ}

theorem Pencil.Gentle.above_down (t : P.Gentle σ) {a b : ℤ} (l : a ≤ b) (h : σ.above θ (P.tw b E)) : σ.above θ (P.tw a E) :=
  (below_imp_iff (σ := σ.toSlicing.comap (P.T a)) (τ := σ.toSlicing.comap (P.T b))).1 (fun _ => t.up l) E h

theorem Pencil.test_tw (P : Pencil D) {τ A} (h : Shear.IsTest σ τ A) (p : 0 ≤ A) (y : ℕ) (E) : |τ (P.tw y E) - τ E| ≤ A * y * P.vert σ E :=
  P.le_mul_vert σ (by positivity) fun j => by
    obtain ⟨Y, t, k⟩ := P.exists_near σ j y E
    grw [h.additive t, add_sub_cancel_left, h.bound, k, mul_assoc]

variable (σ P) in
structure Chain (φ : ℝ) (N Q : D) (Z : ℕ → D) : Prop where
  gentle : P.Gentle σ
  narrow : σ.Between (φ - π / 6) φ N
  below (y : ℕ) : σ.below φ (P.tw y (Z y))
  quot (y : ℕ) : ∃ H, IsExt (Z y) N H ∧ σ.above (φ - π / 2) (P.tw y H) ∧ σ.rk φ (P.tw y H) ≤ σ.rk φ (P.tw y Q)
  step {y z : ℕ} : y ≤ z → ∃ E, IsExt (Z y) (Z z) E ∧ σ.above (φ - π / 2) (P.tw y E) ∧ σ.below (φ - π / 2) (P.tw z E)

namespace Chain
variable (h : Chain σ P φ N Q Z)
include h

set_option quotPrecheck false
local notation "ρ" y:max => σ.proj φ (P.tw (y : ℕ) (Z y))
local notation "ι" y:max => σ.proj (φ - π / 2) (P.tw (y : ℕ) (Z y))
local notation "ρ'" y:max => P.slope (σ.proj φ) (Z y)
local notation "ι'" y:max => P.slope (σ.proj (φ - π / 2)) (Z y)

end Chain
end FormsAsCovers.Rate.Fast
