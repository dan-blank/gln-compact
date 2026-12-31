import GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit FormsAsCovers.Tests Set Filter
variable {n : ℕ} {P₀ P : Type} (T : Sheaves P) (Q : T.Ob → Prop)

def norms : Norms P (T.Ob → ℝ) where
  le D t a := T.Additive Q t ∧ ∀ M, Q M → T.Kills D M → |t M| ≤ a * T.mass M
  mono h l k := ⟨h.1, fun M q d => (h.2 M q (T.kills_mono d fun p _ => l p)).trans (mul_le_mul_of_nonneg_right k (T.mass_nonneg M))⟩
  pos h := ⟨h.1, fun M q d => h.2 M q (T.kills_mono d fun p => by simp +contextual [le_of_lt])⟩
  add h k := ⟨h.1.add k.1, fun M q d => by grw [Pi.add_apply, abs_add_le, h.2 M q d, k.2 M q d, add_mul]⟩
  smul r h := ⟨h.1.smul r, fun M q d => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, h.2 M q d, mul_assoc]⟩

variable [Divisors P₀] {c : P₀ → Chain n} {f : P → P₀} {𝒱 : PointedCone ℝ (P → ℝ)} {h : P₀ → ℝ} {Y : Space P}

end FormsAsCovers.Boundary.Good
