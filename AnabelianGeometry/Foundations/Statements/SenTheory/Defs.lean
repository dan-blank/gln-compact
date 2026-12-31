import Mathlib
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory
def PruferGroup (l : ℕ) : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ m : ℕ, l ^ m • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, by rw [smul_add, pow_add, mul_comm, mul_smul, hm, mul_comm, mul_smul, hn]; simp⟩
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩
variable {l : ℕ} [Fact l.Prime]
abbrev Au (l : ℕ) [Fact l.Prime] := ℂ_[l] ≃+* ℂ_[l]
abbrev FinitePadicSubfield (l : ℕ) [Fact l.Prime] := {k : IntermediateField ℚ_[l] ℂ_[l] // FiniteDimensional ℚ_[l] k}
abbrev PruferCharEmbedding (l : ℕ) [Fact l.Prime] := {E : AddChar (PruferGroup l) ℂ_[l] // Function.Injective E}
def zc : ℤ_[l] →+* ℂ_[l] := (algebraMap ℚ_[l] ℂ_[l]).comp PadicInt.Coe.ringHom
def chi (σ : Au l) : ℂ_[l] := zc ((cyclotomicCharacter ℂ_[l] l σ : ℤ_[l]ˣ) : ℤ_[l])
def IsIsometryFixingField (k : FinitePadicSubfield l) (σ : Au l) : Prop := (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a ∈ k.1, σ a = a
def HoldsOnOpenSubgroup₂ (P : Au l → Prop) : Prop := ∃ k : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k σ → P σ
section N
variable (E : PruferCharEmbedding l) {r : ℕ}
def S (y : PruferGroup l) : ℂ_[l] := E.1 y - 1
end N
def AxV : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ), ρ < 1 → ∃ e : ℕ, 0 < e ∧ ∀ y : ℂ_[l], y ≠ 0 →
  (∀ σ, IsIsometryFixingField k σ → ‖σ y - y‖ ≤ ρ * ‖y‖) → ∃ z : ℤ, ‖y‖ = (l : ℝ) ^ ((z : ℝ) / e)
end PadicSections.G.SectionDatumSenTheory
