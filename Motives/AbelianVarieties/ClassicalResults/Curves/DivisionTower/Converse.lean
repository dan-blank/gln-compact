import Motives.AbelianVarieties.ClassicalResults.Curves.DivisionTower.Defs

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Curves
open ShtukaTheory.Abelian Matrix Polynomial Filter Topology

variable {ℓ : ℕ} [Fact ℓ.Prime] {g r : ℕ}

namespace Converse
variable {C : Tower ℓ g r}

theorem rankLE {D j : ℕ} (h : Split C D j) : RankLE C j D := fun u => by
  obtain ⟨f, -, h, -⟩ := h
  choose w hw using fun i => (h _ (u i).2).exists
  have dep : ¬ LinearIndependent Qbar[X] w := fun l => by simpa using l.fintype_card_le_finrank
  obtain ⟨P, zero, i, ne⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨P, fun z => ne (congrFun z i), ?_⟩
  simp only [← hw, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∑ i, P i * w i k = 0 := by simpa using congrFun zero k
  simp only [← mul_assoc, ← map_mul]
  rw [← Finset.sum_mul, ← map_sum, this, map_zero, zero_mul]

theorem generic {d δ} (G : C.Generic d δ) : Generic' C d δ where
  domain := G.isDomain
  taylor_t := G.taylor_t
  origin := G.origin
  deck_add := G.deck_add
  exists_level := G.exists_level
  level_zero := G.level_zero
  derivation i := G.derivation _ (G.y_mem i)
  rank := by simpa using rankLE (G.split 0)

end Converse

end AbelianMotives.ClassicalResults₂.Curves
