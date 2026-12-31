import AbcConjecture.NumberFields.AllDegrees.WittCalculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.Calculus.TaylorExpansionModuloGrid

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

namespace CopyStage

theorem mem_aWord_sups {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → Witt p} {q : PolynomialsDegreeLT p dep (JetTheory.Kb p) N} (x₀ : LatticeWord (Letter ι V)) (l : List (LatticeWord (Letter ι V)))
    (h0 : q ∈ aWord p dep N y x₀) (hl : ∀ w ∈ l, q ∈ aWord p dep N y w) : q ∈ aWord p dep N y (LatticeWord.sups x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ aWord p dep N y a ⊓ aWord p dep N y (LatticeWord.sups x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem towerDepth_le_succ : ∀ t : TemplateTower ι κ Unit s, templateDepth ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold templateDepth
  split <;> omega

theorem delta_indexWeight_neg_one [Fintype ι] [Fintype κ] (i : Fin s) (y : Pt p (TemplateTower ι κ Unit s) (JetTheory.Kb p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    WittJetsTheory.ComponentsInFiltration (indFil (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (m + 1) (StageTowers κ i) y) (-1) m
      (dlt (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := uni_sub_isobaric_indFil (dep := templateDepth ι κ Unit (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    y (.inl l : TemplateTower ι κ Unit s) (show m < templateDepth ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := uni_sub_isobaric_indFil (dep := templateDepth ι κ Unit (m + 1) s) (K := JetTheory.Kb p) (n := m + 1) (StageTowers κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : TemplateTower ι κ Unit s)
    (show m < templateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [TowerCopyTaylorExpansion.main_mem_towerSet, TowerCopyTaylorExpansion.copy_mem_towerSet, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - templateDepth ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : dlt (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (uni p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (.inl l) -
          Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) y (.inl l)) -
        (uni p (templateDepth ι κ Unit (m + 1) s) (JetTheory.Kb p) (.inr (.inr (.inr (.inl (i, l))))) -
          Pt.map (C : JetTheory.Kb p →+* O (JetTheory.Kb p) (templateDepth ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [dlt, templateUniversalPoint, Pt.map, hy]
    abel
  rw [key]
  exact TowerCopyTaylorExpansion.isobaric_sub hm hc

theorem pointVal_copy [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (bT ι n s k + 1)) (l : ι) :
    pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      pointVal (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [pointVal, Pt.frob, pointBase, templateDepth]

end CopyStage

end AbcNumberFields.DegreeFree.Calc
