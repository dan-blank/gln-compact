import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part04

noncomputable section

namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.X.E
open ProPGrothendieck.CurveTowers.T.B (exists_continuous_monoidHom_of_additiveOn additiveOn_of_continuous_monoidHom conj_action_pow_apply abv_sub_one_le_of_abv_pow_pow_sub_one_le)
open AbsoluteGrothendieck.L0 (Qb)
theorem abv_add_one_pow_prime_pow_sub_lt_one {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vp : v p < 1) {a : F} (h : v a ≤ 1) (u : ℕ) : v ((a + 1) ^ p ^ u - 1 - a ^ p ^ u) < 1 := by
  let O : Subring F := { carrier := {a | v a ≤ 1}, mul_mem' := fun a b => (map_mul v _ _).trans_le (mul_le_one₀ a (v.nonneg _) b), one_mem' := v.map_one.le
                         add_mem' := fun a b => (na _ _).trans (max_le a b), zero_mem' := v.map_zero.trans_le zero_le_one, neg_mem' := fun a => (v.map_neg _).trans_le a }
  obtain ⟨r, e⟩ : ∃ r : O, (⟨a, h⟩ + 1 : O) ^ p ^ u = ⟨a, h⟩ ^ p ^ u + 1 ^ p ^ u + p * r := (exists_add_pow_prime_pow_eq hp.out (⟨a, h⟩ : O) 1 u).elim fun r e => ⟨_, by simpa only [mul_assoc] using e⟩
  rw [show (a + 1) ^ p ^ u = a ^ p ^ u + 1 + p * r by simpa using congrArg Subtype.val e, show ∀ x y : F, x + 1 + y - 1 - x = y from fun _ _ => by ring, map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) r.2).trans_lt vp
open T.L in
theorem leadingTerms_cd' (d1 : L.D1) (cd : L.CircleCoreStatement) : ForAllCyclicTowers fun p _ Y T v D ζ ϱ τ T₀ m => ∀ S w 𝓃, m = D S → L.CircleCoordinateLeadingForm T v ζ ϱ τ T₀ S w 𝓃 (CurveTowers.X.L.Q0 T v D ζ ϱ τ S w 𝓃) → ∀ N (B : Set T.KK) n₁ (ω : Qb p) (W : ℕ → ResidueDisc₂ T.KK) c₀ (H : OpenSubgroup Y.Q) E φ (c : MulAut Y.Q) n u C
    (𝓖 : ℕ → AddSubgroup (Y.Q → ℤ_[p])), IsPrimitiveRoot ω n₁ → ¬ p ∣ n₁ → CircleFieldAndGroup T v N (W '' Set.Iio n₁) → (∀ j : ℕ, L.LeadingTermHasZeroOfOrder T v D ζ S c₀ (ω ^ j) n (u + C) C (H.toSubgroup.comap (c ^ j).toMonoidHom) (E ∘ ⇑(c ^ j)) ∧ S - algebraMap _ _ (ω ^ j) ∈ B ∧
      CurveTowers.T.L.IsUnbranchedDiscParameter₂ T v D (W j) (S - algebraMap _ _ (ω ^ j)) ∧ L.ActsOnGroupBy T v N (φ ^ j) (c ^ j) ∧ ⇑(φ ^ j) '' LocalDiscRegularFunctions T (W j) = LocalDiscRegularFunctions T (W 0) ∧ ∀ d, τ ((c ^ j) d) = τ d ∧ ∀ k, d ∈ CyclicTowerLevel₂ τ k → w k ((c ^ j) d) = w k d) → Monotone 𝓖 → E ∈ 𝓖 0 → (∀ k a, (cj T₀ ^ a) (w k) ∈ 𝓖 k) →
    (∀ γ ∉ H, τ γ = 1 → ∃ k, ∃ G ∈ 𝓖 k, ∃ a ∈ H.toSubgroup.normalCore, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ k) G ∧ τ a = 1 ∧ G (γ * a * γ⁻¹) ≠ G a) → ∃ b, ∃ G ∈ 𝓖 b, ∃ l : ↥(H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) →* Multiplicative ℤ_[p], (∀ d, (l d).toAdd = G d) ∧
      ∀ n' ≤ n₁ * p ^ u * (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b).index, ∃ f : Fin n' → ℕ, L.OneOrbitOfSimpleZeros T v D ζ l N B (L.MapConjugates N (φ ^ f ·)) fun x y => ∃ G ∈ 𝓖 b, LocalSubgroupMapCondition (H.toSubgroup ⊓ CyclicTowerLevel₂ τ b) G ∧ G x ≠ G y := by
  intro p _ Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o c N B n₁ ω W c₀ H E φ 𝒹 n u' C 𝓖 f3 pm cz h mg e0 wg gc
  have : NeZero n₁ := ⟨fun o => pm (o ▸ dvd_zero _)⟩
  have := cd p Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, d1 p Y T v D x ζ O a1 a2 a3 a4 a5 a6 a7 ϱ τ T₀ m b1 b2 b3 b4 b5 b6 b7 S e w o c⟩
    N B (Fin n₁) 0 (ω ^ ·.1) (W ·.1) c₀ (fun j => H.comap (𝒹 ^ j.1).toMonoidHom (h j).2.2.2.1.1) (fun j => E ∘ ⇑(𝒹 ^ j.1)) (φ ^ ·.1) (𝒹 ^ ·.1) n n₁ _ C 𝓖 (fun i j o => Fin.ext (f3.pow_inj i.2 j.2 o)) pm
    (by rwa [show (fun j : Fin _ => W j.1) = W ∘ Fin.val from rfl, Set.range_comp, Fin.range_val]) fun j => let ⟨a, b, c, d, e, f⟩ := h j
      ⟨by rw [pow_right_comm, f3.pow_eq_one, one_pow], a, b, c, d, e, fun x => ⟨(f x).1, .rfl, fun _ => rfl, (f x).2⟩⟩
  obtain ⟨b, G, g, l, u, z⟩ := this mg e0 wg gc
  exact ⟨b, G, g, l, u, fun n' k => (z n' (by rw [Nat.card_fin, pow_add, ← mul_assoc, mul_right_comm]; exact Nat.mul_le_mul_right _ k)).elim fun f y => ⟨fun i => f i, y⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
