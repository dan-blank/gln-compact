import AbelianVarieties.EllipticCurves.TateBadReductionPoints

namespace Map
open WeierstrassCurve Polynomial IsLocalRing
open scoped Classical

section
variable {A α : Type*} [AddCommGroup A] {H : AddSubgroup A} {r : A → α → Prop} {s : Finset α}

variable (H r s) in
def Labels : Prop := (∀ z, z ∈ s ↔ ∃ a ∉ H, r a z) ∧
  ∀ a ∉ H, ∀ b ∉ H, ∀ z w, r a z → r b w → (a - b ∈ H ↔ z = w)

lemma Labels.index_eq (h : Labels H r s) (hr : ∀ a ∉ H, ∃ z, r a z) : H.index = 1 + s.card := by
  choose g hg hg' using fun z : s => (h.1 z).1 z.2
  have : Function.Bijective fun z : Option s => (QuotientAddGroup.mk (z.elim 0 g) : A ⧸ H) := by
    refine ⟨?_, QuotientAddGroup.mk_surjective.forall.2 fun a => ?_⟩
    · rintro (_ | z) (_ | w) <;> simp [QuotientAddGroup.eq_iff_sub_mem, eq_comm (a := (0 : A ⧸ H)), hg]
      exact fun e => Subtype.ext ((h.2 _ (hg z) _ (hg w) _ _ (hg' z) (hg' w)).1 e)
    by_cases ha : a ∈ H
    · exact ⟨none, QuotientAddGroup.eq_iff_sub_mem.2 (by simpa)⟩
    obtain ⟨z, hz⟩ := hr a ha
    exact ⟨some ⟨z, (h.1 z).2 ⟨a, ha, hz⟩⟩,
      QuotientAddGroup.eq_iff_sub_mem.2 ((h.2 _ (hg _) _ ha _ _ (hg' _) hz).2 rfl)⟩
  simp [AddSubgroup.index, ← Nat.card_eq_of_bijective _ this, add_comm]

end

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}
  (hπ : Irreducible π)
include hπ

lemma exists_inv {u : R} (h : ¬π ∣ u) : ∃ w, u * w = 1 :=
  (notMem_maximalIdeal.1 (by rwa [hπ.maximalIdeal_eq, Ideal.mem_span_singleton])).exists_right_inv

lemma dvd_of_eq' {z : R} (n : ℕ) (w : R) (h : π ^ n * z = π ^ (n + 1) * w) : π ∣ z :=
  ⟨w, mul_left_cancel₀ (pow_ne_zero n hπ.ne_zero) (by rw [h]; ring)⟩

variable {a₁ a₂ : R} (h₁ : V.a₁ = π * a₁) (h₂ : V.a₂ = π * a₂)
include h₁ h₂

variable {e : ℕ} {a a₃ a₄ a₆ : R} (h₄ : V.a₄ = π ^ (e + 2) * a₄)
include h₄

variable [HenselianLocalRing R] [(V.baseChange K).IsElliptic]

end Map
