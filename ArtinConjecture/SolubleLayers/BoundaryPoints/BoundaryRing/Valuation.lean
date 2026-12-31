import ArtinConjecture.SolubleLayers.BoundaryPoints.TripleSequences

namespace ArtinSoluble.D.BoundaryPointRing

open Filter Topology

variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C]

def Dom (a b : Idx → ℝ) : Prop := ∀ r : ℝ, 1 < r → ∀ᶠ t in U3, a t ≤ r * b t

theorem Dom.trans {a b c : Idx → ℝ} (h : Dom a b) (k : Dom b c) : Dom a c := fun r hr => by
  have s : 1 < √r := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  filter_upwards [h _ s, k _ s] with t h k
  grw [h, k, ← mul_assoc, Real.mul_self_sqrt (by linarith)]

theorem valuation_le {a b : Idx → C} : (Val p C).valuation (Lim.mk a) ≤ (Val p C).valuation (Lim.mk b) ↔ Dom (‖a ·‖) (‖b ·‖) := by
  rw [ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨⟨c, hc⟩, e⟩ r hr
    obtain ⟨c, rfl⟩ := Lim.mk_surjective c
    filter_upwards [mk_mem_val.1 hc r hr, Lim.mk_eq.1 ((map_mul Lim.mk c b).trans e)] with t h e
    exact e ▸ norm_mul_le_of_le h le_rfl
  · refine fun h => ⟨⟨Lim.mk (a / b), mk_mem_val.2 fun r hr => (h r hr).mono fun t h => ?_⟩,
      (map_mul Lim.mk _ _).symm.trans (Lim.mk_eq.2 ((h 2 one_lt_two).mono fun t h => ?_))⟩
    · exact (norm_div _ _).trans_le (div_le_of_le_mul₀ (norm_nonneg _) (by linarith) h)
    · exact div_mul_cancel_of_imp fun z => by simpa [z] using h

variable (p) in
def HasSequenceValuation (a : Lim C) (N : ℕ → ℝ) : Prop :=
  ∃ u, (Val p C).valuation a = (Val p C).valuation (Lim.mk u) ∧ Dom (‖u ·‖) (N ·.1) ∧ Dom (N ·.1) (‖u ·‖)

variable {a b : Lim C} {N M : ℕ → ℝ}

theorem HasSequenceValuation.le_iff (h : HasSequenceValuation p a N) (k : HasSequenceValuation p b M) :
    (Val p C).valuation a ≤ (Val p C).valuation b ↔ ∀ r : ℝ, 1 < r → ∀ᶠ j in NatHyperfilter, N j ≤ r * M j := by
  obtain ⟨u, e, u1, u2⟩ := h
  obtain ⟨v, e', v1, v2⟩ := k
  rw [e, e', valuation_le]
  exact Iff.trans ⟨fun h => (u2.trans h).trans v1, fun h => (u1.trans h).trans v2⟩ (by simp [Dom, eventually_tripleUltrafilter_iff])

theorem HasSequenceValuation.le (h : HasSequenceValuation p a N) (k : HasSequenceValuation p b M) (h0 : ∀ j, 0 ≤ N j) (le : ∀ j, N j ≤ M j) : (Val p C).valuation a ≤ (Val p C).valuation b :=
  (h.le_iff k).2 fun _ hr => .of_forall fun j => (le j).trans (le_mul_of_one_le_left ((h0 j).trans (le j)) hr.le)

end ArtinSoluble.D.BoundaryPointRing
