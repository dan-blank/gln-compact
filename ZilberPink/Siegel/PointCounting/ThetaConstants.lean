import ZilberPink.Siegel.Defs
import ZilberPink.Siegel.PointCounting.SymmetricMatrices

set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.Count
open Matrix Complex IdempotentFiltration

variable {g : ℕ}

theorem omL_mul_eq_zero_iff {n : Type} (τ : Pt g) (Z : Matrix (SymplecticIndex g) n ℂ) : omL τ * Z = 0 ↔ PeriodIdempotent τ * Z = 0 := by
  have e1 : PeriodIdempotent τ = fromRows (1 : Pt g) (0 : Pt g) * omL τ := by
    simp [PeriodIdempotent, omL, fromRows_mul_fromCols]
  have e2 : omL τ = fromCols (1 : Pt g) (0 : Pt g) * PeriodIdempotent τ := by
    simp [PeriodIdempotent, omL, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem mul_omR_eq_zero_iff {n : Type} (τ : Pt g) (Z : Matrix n (SymplecticIndex g) ℂ) :
    Z * omR τ = 0 ↔ Z * (1 - PeriodIdempotent τ) = 0 := by
  have e0 : 1 - PeriodIdempotent τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, PeriodIdempotent, fromBlocks_add]
    simp
  have e1 : 1 - PeriodIdempotent τ = omR τ * fromCols (0 : Pt g) (1 : Pt g) := by
    rw [e0, omR, fromRows_mul_fromCols]
    simp
  have e2 : omR τ = (1 - PeriodIdempotent τ) * fromRows (0 : Pt g) (1 : Pt g) := by
    rw [e0, omR, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem keeps_iff (v : MatrixTensorSquare₂ g ℂ) (τ : Pt g) : Keeps v τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => v e.1 e.2) (PeriodIdempotent τ) := by
  have h : ∀ Y : Mat g ℂ, omL τ * Y * omR τ = 0 ↔ PeriodIdempotent τ * Y * (1 - PeriodIdempotent τ) = 0 := fun Y => by
    rw [mul_omR_eq_zero_iff, Matrix.mul_assoc, omL_mul_eq_zero_iff, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, omL_mul_eq_zero_iff, omL_mul_eq_zero_iff, mul_omR_eq_zero_iff, mul_omR_eq_zero_iff]
  rfl

theorem keeps_of (d : I8 g → ℂ) (τ : Pt g) :
    Keeps (Matrix.of fun x y => d (x, y)) τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent τ) := keeps_iff _ _

theorem keeps_int (v : MatrixTensorSquare₂ g ℤ) (τ : Pt g) :
    Keeps (v.map (Int.cast : ℤ → ℂ)) τ ↔ PreservesIdempotentFiltration (tensorToMatrixLinearMap fun e => ((v e.1 e.2 : ℤ) : ℂ)) (PeriodIdempotent τ) :=
  keeps_iff _ _

theorem arc_of_disc (Q : Pt g → Prop) (v : MatrixTensorSquare₂ g ℤ) (p : Pt g)
    (h : Disc (fun d τ => Q τ ∧ PreservesIdempotentFiltration (tensorToMatrixLinearMap d) (PeriodIdempotent τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → Pt g) (w : ℂ → MatrixTensorSquare₂ g ℂ),
      Arc τ ∧ Hol (ent w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ RkLe 1 (ent w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ siegel g ∧ Q (τ t)) ∧ Keeps (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have he : ent (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (keeps_of (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := h6 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

end SiegelZilberPink.Count
