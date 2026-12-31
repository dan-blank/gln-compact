import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogeniesAndForms

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {s s' : Fin n → ℂ} {ρ : Mx g ℤ_[l]}

omit [Fact l.Prime] in
lemma kk_prop (hU : SupRow) (hS : Std Φ Z c) (h : s ∈ Φ.T) (x y : Vr g) : (∃ a : ℂ, kk Φ s (rc x) = a • kk Φ s (rc y)) ↔ ∃ m, x - y = zr (4 • m) := by
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, h0, h1⟩ := hβ s h
  rw [← (hU g _ (hS.sieg s h).1 x).2 y]
  refine exists_congr fun a => ?_
  simp only [funext_iff, kk, h1, Pi.smul_apply, smul_eq_mul, Xv, mul_left_comm a, mul_right_inj' h0]
  exact β.forall_congr_right (q := fun b => X0 (Z s) b x = a * X0 (Z s) b y)

end MumfordTateTateForms.LG.LevelRing.P
