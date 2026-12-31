import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Defs
import GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.Defs
import GaussianModel.FormsAsCovers.ShtukaGraph.Main

noncomputable section

namespace FormsAsCovers.Boundary.Long

set_option linter.style.haveILetI false

open _root_.FormsAsCovers.Graph Grand Grand.Limit Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global

abbrev pull {P Q : Type} [Divisors P] [Nonempty Q] (f : Q → P) : Divisors Q where
  majorant q := majorant (f q)
  units := (units P).map (LinearMap.funLeft ℝ ℝ f)
  cone := {u | ∀ ε > (0 : ℝ), ∃ v : P → ℝ, IsConvex v ∧ ∀ q, |u q - v (f q)| ≤ ε * majorant (f q)}
  nonempty := ‹_›
  majorant_pos _ := majorant_pos _
  majorant_mem ε p := ⟨majorant, Divisors.majorant_mem, fun q => by simpa using (mul_pos p (majorant_pos (f q))).le⟩
  unit_mem := by
    rintro _ ⟨u, m, rfl⟩ ε p
    exact ⟨u, Divisors.unit_mem m, fun q => by simpa using (mul_pos p (majorant_pos (f q))).le⟩
  exists_le {u} h := by
    obtain ⟨v, c, l⟩ := h 1 one_pos
    obtain ⟨M, k⟩ := Divisors.exists_le c
    exact ⟨M + 1, fun q => by linarith [l q, k (f q), abs_sub_abs_le_abs_sub (u q) (v (f q))]⟩
  add_mem {u v} a b ε p := by
    obtain ⟨x, c, l⟩ := a _ (half_pos p)
    obtain ⟨y, d, k⟩ := b _ (half_pos p)
    refine ⟨x + y, Divisors.add_mem c d, fun q => ?_⟩
    have := abs_le.1 (l q); have := abs_le.1 (k q)
    simp only [Pi.add_apply, abs_le]; constructor <;> linarith
  smul_mem {u c} z a ε p := by
    obtain ⟨x, d, l⟩ := a (ε / (c + 1)) (by positivity)
    refine ⟨c • x, Divisors.smul_mem z d, fun q => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg z]
    calc _ ≤ (c + 1) * (ε / (c + 1) * majorant (f q)) := mul_le_mul (by simp) (l q) (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  sup_mem {u v} a b ε p := by
    obtain ⟨x, c, l⟩ := a _ p
    obtain ⟨y, d, k⟩ := b _ p
    exact ⟨x ⊔ y, Divisors.sup_mem c d, fun q => (abs_max_sub_max_le_max ..).trans (max_le (l q) (k q))⟩
  limit_mem {u} h ε p := by
    obtain ⟨v, a, l⟩ := h _ (half_pos p)
    obtain ⟨x, c, k⟩ := a _ (half_pos p)
    exact ⟨x, c, fun q => by linarith [l q, k q, abs_sub_le (u q) (v q) (x (f q))]⟩

variable {n : ℕ} [HasField n] (P : Type) [PairPlaces n P]

end FormsAsCovers.Boundary.Long
