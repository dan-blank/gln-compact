import AbelianVarieties.PadicPeriodBound.GradedLattices.WeightedIndependentSums
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.Basic

open Fintype Finset Matrix
open scoped NNReal
noncomputable section
namespace PeriodBoundGradedLattices.Ar
open AbcFoundations HCone Classical HeightLimitLattices HeightLimitLattices.Nm

theorem mod_mul_iff {a : ℕ} (ha : 0 < a) (b x y : ℕ) : x % (a * b) = y % (a * b) ↔ x % a = y % a ∧ x / a % b = y / a % b := by
  refine ⟨fun h => ?_, fun h => by rw [Nat.mod_mul, Nat.mod_mul, h.1, h.2]⟩
  have e : x % a = y % a := by rw [← Nat.mod_mul_right_mod x a b, h, Nat.mod_mul_right_mod]
  rw [Nat.mod_mul, Nat.mod_mul, e] at h
  exact ⟨e, Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel h)⟩
theorem gradedLattices_lemma1 {a l : ℕ} (ha : 0 < a) (hl : 0 < l) (x y : ℕ) : ∀ b, x % (a * l ^ b) = y % (a * l ^ b) ↔
    x % a = y % a ∧ ∀ i < b, x / a / l ^ i % l = y / a / l ^ i % l
  | 0 => by simp
  | b + 1 => by
    rw [pow_succ, ← mul_assoc, mod_mul_iff (by positivity), gradedLattices_lemma1 ha hl x y b, Nat.forall_lt_succ_right, and_assoc,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]

variable {R : Type} [Fintype R] {N ρ Nf l I : ℕ} [NeZero N]
theorem mod_iff {d : ℕ} (h : d ∣ N) (u v : ZMod N) : u.val % d = v.val % d ↔ (d : ZMod N) ∣ u - v := by
  constructor
  · intro e
    have := map_dvd (Int.castRingHom (ZMod N)) (Nat.ModEq.dvd (Nat.ModEq.symm e))
    simpa using this
  · intro e
    have := map_dvd (ZMod.castHom h (ZMod d)) e
    rw [map_natCast, ZMod.natCast_self, zero_dvd_iff, map_sub, sub_eq_zero] at this
    rw [← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val, ZMod.natCast_val]
    exact this
def GT {ι : Type} (Γ : ι → Type) (Γ₀ Γ₁ : Type) {κ : Type} : ι ⊕ Option κ → Type
  | .inl k => Γ k
  | .inr none => Γ₀
  | .inr (some _) => Γ₁
instance {ι : Type} (Γ : ι → Type) (Γ₀ Γ₁ κ : Type) [∀ k, Fintype (Γ k)] [Fintype Γ₀] [Fintype Γ₁] :
    ∀ k : ι ⊕ Option κ, Fintype (GT Γ Γ₀ Γ₁ k)
  | .inl k => inferInstanceAs (Fintype (Γ k))
  | .inr none => ‹_›
  | .inr (some _) => ‹_›
variable {ι : Type} [Fintype ι] {Γ : ι → Type} [∀ k, Fintype (Γ k)] [NeZero l]
variable {F : Type} [Field F] (W : LeveledPartitionPartyModel F) {Ω : Type} [Fintype Ω] {K : Finset Name} (e : Wd K ≃ Ω) (p : Ω → R → ZMod N)
end PeriodBoundGradedLattices.Ar
