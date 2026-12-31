import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MvPolynomial Module Vl
open MumfordTateTateForms.N (mx)
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {V k : Type} [Field k] [Fintype V] {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {s s' : Option V → ℕ} {n : ℕ}
  {φ φ' : Matrix κ ι (LL V k)} {θ θ' : Matrix (κ × Box s) (ι × Box s) k} {w w' u u' : ℝ}
abbrev SeriesVectorSubspace (V k : Type) [Field k] (ι : Type) := Submodule (LevelCoefficients V k) (ι → LL V k)
def MapsOrderModulo (m n : ℕ) (φ : Matrix κ ι (LL V k)) (W : SeriesVectorSubspace V k κ) : Prop := ∀ x ∈ Lat V k ι m, φ *ᵥ x ∈ Lat V k κ n ⊔ W
variable (s) in
def R0 (w u : ℝ) (φ : Matrix κ ι (LL V k)) (θ : Matrix (κ × Box s) (ι × Box s) k) : Prop := ∃ (W : SeriesVectorSubspace V k κ) (U : Submodule k (ι × Box s → k)),
  IsSmallSubspace w W ∧ cod U ≤ u ∧ MapsOrderModulo (s none) (s none) φ W ∧ ∀ x ∈ U, emb (θ *ᵥ x) - φ *ᵥ emb x ∈ Lat V k κ (s none) ⊔ W
theorem card_edge {V : Type} [Fintype V] [DecidableEq V] {s : V → ℕ} (v : V) (d : ℕ) :
    card {a : ι × ExponentBox₅ s // s v ≤ a.2 v + d} * s v ≤ d * card (ι × ExponentBox₅ s) := by
  suffices card ({a : ι × ExponentBox₅ s // s v ≤ a.2 v + d} × Fin (s v)) ≤ card (Fin d × ι × ExponentBox₅ s) by rwa [card_prod, card_prod (Fin d), card_fin, card_fin] at this
  refine card_le_of_injective (fun a => (⟨a.1.1.2 v + d - s v, by have := a.1.2; have := (a.1.1.2 v).2; omega⟩, a.1.1.1, Function.update a.1.1.2 v a.2)) ?_
  rintro ⟨⟨⟨i, e⟩, h⟩, c⟩ ⟨⟨⟨i', e'⟩, h'⟩, c'⟩ z
  simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at *
  refine ⟨⟨z.2.1, funext fun v' => ?_⟩, by simpa using congrFun z.2.2 v⟩
  by_cases q : v' = v
  · subst q; exact Fin.ext (by have := z.1; dsimp only at h h'; omega)
  · simpa [q] using congrFun z.2.2 v'
theorem cod_edge {V J : Type} [Fintype V] [DecidableEq V] [Fintype J] {s : V → ℕ} (f : J → V) {d : J → ℕ} {ε : ℝ} (p : ∀ v, 0 < s v)
    (h : ∀ v, (d v : ℝ) ≤ ε * s (f v)) : cod (⨅ v, zc k fun a : ι × ExponentBox₅ s => s (f v) ≤ a.2 (f v) + d v) ≤ card J * (ε * card (ι × ExponentBox₅ s)) := by
  refine (cod_iInf _).trans ((Finset.sum_le_card_nsmul _ _ _ fun v _ => (codim_zeroCoordinates_le_card _).trans ?_).trans_eq (nsmul_eq_mul _ _))
  have := (Nat.cast_le (α := ℝ)).2 (card_edge (ι := ι) (s := s) (f v) (d v))
  push_cast at this
  refine le_of_mul_le_mul_right (le_trans (by convert this) ?_) (Nat.cast_pos.2 (p (f v)))
  exact (mul_le_mul_of_nonneg_right (h v) (Nat.cast_nonneg _)).trans_eq (by ring)
end JetModuleSystems.S
