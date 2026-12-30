module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NullFactorLevelTwo

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.LevelTwo

open Matrix

variable {g : ℕ}

lemma congruentOne_two_iff {ι : Type} [DecidableEq ι] {M : Matrix ι ι ℤ} :
    CongruentOne 2 M ↔ ∀ i j, (2 : ℤ) ∣ (M - 1) i j := by
  simp only [CongruentOne, Nat.cast_ofNat]

lemma congruentOne_two_of_mul_eq_one {ι : Type} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℤ} (hNM : N * M = 1) (hM : CongruentOne 2 M) : CongruentOne 2 N := by
  rw [congruentOne_two_iff] at *
  intro i j
  have e : N - 1 = -(N * (M - 1)) := by rw [mul_sub, hNM, mul_one]; abel
  rw [e, neg_apply, dvd_neg, mul_apply]
  exact Finset.dvd_sum fun k _ => (hM k j).mul_left _

lemma LevelTwoGenerator.inv {γ : symplecticGroup (Fin g) ℤ} (h : LevelTwoGenerator γ.1) :
    LevelTwoGenerator (γ⁻¹).1 := by
  have key : ∀ N, γ.1 * N = 1 → (γ⁻¹).1 = N := fun N hN => by
    calc (γ⁻¹).1 = (γ⁻¹).1 * (γ.1 * N) := by rw [hN, mul_one]
      _ = N := by
        rw [← mul_assoc, ← MulMemClass.coe_mul, inv_mul_cancel, OneMemClass.coe_one, one_mul]
  rcases h with ⟨B, hB, hγ⟩ | ⟨B, hB, hγ⟩ | ⟨U, hU, hU2, hγ⟩
  · refine Or.inl ⟨-B, hB.neg, key _ ?_⟩
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inl ⟨-B, hB.neg, key _ ?_⟩)
    rw [hγ, fromBlocks_multiply]; simp
  · refine Or.inr (Or.inr ⟨U⁻¹, isUnit_nonsing_inv_det U hU,
      congruentOne_two_of_mul_eq_one (nonsing_inv_mul U hU) hU2, key _ ?_⟩)
    rw [hγ, nonsing_inv_nonsing_inv U hU, fromBlocks_multiply]
    simp [mul_nonsing_inv U hU, ← transpose_mul]

def blockDiagonal (U V : Matrix (Fin g) (Fin g) ℤ) (h : U * V = 1) :
    symplecticGroup (Fin g) ℤ :=
  ⟨fromBlocks U 0 0 Vᵀ, SymplecticGroup.fromBlocks_mem_iff.2 ⟨by simp, by simp, by
    rw [← transpose_mul, mul_eq_one_comm.1 h]; simp⟩⟩

def FixesOutside (F : Finset (Fin g)) (γ : symplecticGroup (Fin g) ℤ) : Prop :=
  ∀ j ∉ F, γ.1 *ᵥ Sum.elim (Pi.single j 1) 0 = Sum.elim (Pi.single j 1) 0 ∧
    γ.1 *ᵥ Sum.elim (0 : Fin g → ℤ) (Pi.single j 1) =
      Sum.elim (0 : Fin g → ℤ) (Pi.single j 1)

lemma FixesOutside.mul {F : Finset (Fin g)} {γ δ : symplecticGroup (Fin g) ℤ}
    (hγ : FixesOutside F γ) (hδ : FixesOutside F δ) : FixesOutside F (γ * δ) := by
  intro j hj
  simp only [MulMemClass.coe_mul, ← mulVec_mulVec, (hδ j hj).1, (hδ j hj).2, (hγ j hj).1,
    (hγ j hj).2, and_self]

def Primitive (v : Fin g ⊕ Fin g → ℤ) : Prop :=
  ∀ d : ℤ, (∀ x, d ∣ v x) → IsUnit d

lemma Primitive.mulVec {v : Fin g ⊕ Fin g → ℤ} (hv : Primitive v)
    (γ : symplecticGroup (Fin g) ℤ) : Primitive (γ.1 *ᵥ v) := by
  intro d hd
  apply hv d
  have hv' : v = (γ⁻¹).1 *ᵥ (γ.1 *ᵥ v) := by
    rw [mulVec_mulVec, ← MulMemClass.coe_mul, inv_mul_cancel]; simp
  intro x
  rw [hv']
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.dvd_sum fun y _ => Dvd.dvd.mul_left (hd y) _

end AbcNumberFields.ThetaHeights.LevelTwo
