import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AddingVariables.LeafModule

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 Filter Topology
noncomputable section

def firstVariablesEmbedding (m m2 : ℕ) : Fin (m + 1) ↪ Fin (m + m2 + 1) := Fin.castLEEmb (by omega)

theorem firstVariablesEmbedding_zero (m m2 : ℕ) : firstVariablesEmbedding m m2 0 = 0 := rfl
theorem firstVariablesEmbedding_succ (m m2 : ℕ) (i : Fin m) : firstVariablesEmbedding m m2 i.succ = (Fin.castAdd m2 i).succ := rfl
theorem natAdd_succ_not_mem_range_firstVariablesEmbedding (m m2 : ℕ) (i : Fin m2) : (Fin.natAdd m i).succ ∉ Set.range (firstVariablesEmbedding m m2) := by
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  have h2 := j.2
  simp [firstVariablesEmbedding] at this
  omega

theorem leaf_radius_nonneg {p : ℕ} [Fact p.Prime] {m : ℕ} (Z : LeafData₂ p m) (n : ℕ) (a : Fin m → ℕ∞) (i : Fin (m + 1)) :
    0 ≤ rd p Z.R Z.δ n a i := by
  have hR : 0 < Z.R := by simpa [pr, rd] using (Z.gen 0 0).1
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [rd, Fin.cons_zero]; positivity
  · have h : 0 < Z.δ i * Z.R := by simpa [pr, rd] using (Z.gen 0 i.succ).1
    have := pos_of_mul_pos_left h hR.le
    simp only [rd, Fin.cons_succ]; positivity

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AddingVariables
