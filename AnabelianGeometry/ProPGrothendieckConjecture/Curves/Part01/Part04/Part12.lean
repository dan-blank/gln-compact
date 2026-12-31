import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part11
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part11
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.ClassCount

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p}
structure lhK (X : S.CharPTower p) (t : X.E) : Prop where
  pp : p.Prime
  p2 : p ≠ 2
  ok : IsUnramifiedOrdinaryGenusOne X
  tf : ∃ f, X.IsFixedBySubgroup₆ ⊤ f ∧ t = X.d f / f
  t0 : t ≠ 0
  pa : ∀ W, IsPlaceTrivialOnConstants X.k W → ∃ s, X.IsParameterAtPlace W s
  un : ∀ W s, X.IsParameterAtPlace W s → W.valuation (X.d s / t) = 1
  ev : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, ∃ c : X.k, hasValueAt₂ (E := X.E) W a c
  od : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ≠ 0, ∃ n, HasOrderAt₂ X W a n
  ct : ∀ a, (∀ W, IsPlaceTrivialOnConstants X.k W → a ∈ W) → ∃ c, a = algebraMap X.k X.E c
  cm : ∀ a b : X.F, a * b = b * a
  rr : ∀ (V : OpenSubgroup X.F) n (S : Fin n → _) d, PlacesInDistinctOrbits X V S → 0 < ∑ i, d i → Module.finrank X.k (DivisorSectionSpace X V S d) = ∑ i, d i
  rg : ∀ W, IsPlaceTrivialOnConstants X.k W → ∀ a ∈ W, X.d a / t ∈ W
variable (X) in
def levelSubfield (V : Subgroup X.F) : Subfield X.E where
  carrier := {a | X.IsFixedBySubgroup₆ V a}
  mul_mem' u v γ m := by rw [smul_mul', u γ m, v γ m]
  one_mem' γ _ := smul_one γ
  add_mem' u v γ m := by rw [smul_add, u γ m, v γ m]
  zero_mem' γ _ := smul_zero γ
  neg_mem' u γ m := by rw [smul_neg, u γ m]
  inv_mem' _ u γ m := by rw [smul_inv'', u γ m]
variable {V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' t z z' : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E}
theorem div_mem_of_valuation_le₂ (h : W.valuation a ≤ W.valuation b) : a / b ∈ W := (W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ h zero_le)
theorem valuation_le_of_div_mem (h : a / b ∈ W) (n : b ≠ 0) : W.valuation a ≤ W.valuation b := by
  rwa [← W.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)] at h
theorem mem_and_inv_mem_of_valuation_eq_one (h : W.valuation a = 1) : a ∈ W ∧ a⁻¹ ∈ W := ⟨(W.valuation_le_one_iff _).1 h.le, (W.valuation_le_one_iff _).1 (by simp [h])⟩
end ProPGrothendieck.CurveTowers.A.H
