import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {Q : Type} [Group Q] {c d e : Q → Q}
variable {p : ℕ} [Fact p.Prime] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ]
theorem MarkedOuterAction.io (A : MarkedOuterAction p x k κ) {e f} (h : A.π e = A.π f) : DifferByInner (A.ρ e) (A.ρ f) := let ⟨q, o⟩ := A.inn (f * e⁻¹) (by simp [h]); ⟨q, fun y => by simpa using o (A.ρ e y)⟩
omit [Fact p.Prime] in
theorem IsCompatiblePrimitiveRootSystem₄.map {κ' : Type} [Field κ'] (f : κ →+* κ') {ζ : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) : IsCompatiblePrimitiveRootSystem₄ p fun m => f (ζ m) := fun m => ⟨(h m).1.map_of_injective f.injective, by rw [← map_pow, (h m).2]⟩
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω}
variable (V) in
def HasValueAtPlace₄ (f : Ω) (c : K) : Prop := V.valuation (f - algebraMap K Ω c) < 1
theorem hasValueAtPlace_algebraMap_const (c : K) : HasValueAtPlace₄ V (algebraMap K Ω c) c := by simp [HasValueAtPlace₄]
variable {f g : Ω} {c d : K}
theorem HasValueAtPlace₄.sub (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f - g) (c - d) := by
  rw [HasValueAtPlace₄, (algebraMap K Ω).map_sub, sub_sub_sub_comm]; exact V.valuation.map_sub_lt a b
variable (h : IsPlaceTrivialOnConstants K V)
include h
theorem HasValueAtPlace₄.le (a : HasValueAtPlace₄ V f c) : V.valuation f ≤ 1 := by
  simpa using V.valuation.map_add_le (le_of_lt a) (V.valuation_le_one ⟨_, h.2 _ (isAlgebraic_algebraMap c)⟩)
theorem HasValueAtPlace₄.mul (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f * g) (c * d) := by
  rw [HasValueAtPlace₄, show f * g - algebraMap K Ω (c * d) = (f - algebraMap K Ω c) * g + (g - algebraMap K Ω d) * algebraMap K Ω c by rw [map_mul]; ring]
  exact V.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le a (b.le h)) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le b ((hasValueAtPlace_algebraMap_const c).le h))
theorem HasValueAtPlace₄.uniq (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V f d) : c = d := sub_eq_zero.1 (HigherDimensionalSources.eq_zero_of_valuation_algebraMap_lt_one₂ (fun c => h.2 _ (isAlgebraic_algebraMap c)) (by simpa [HasValueAtPlace₄, -map_sub] using a.sub b))
theorem HasValueAtPlace₄.one (a : HasValueAtPlace₄ V f c) (o : c ≠ 0) : V.valuation f = 1 := (a.le h).eq_of_not_lt fun l => o (a.uniq h (by simpa [HasValueAtPlace₄] using l))
end
end ProPGrothendieck.MarkedLine
end

noncomputable section
