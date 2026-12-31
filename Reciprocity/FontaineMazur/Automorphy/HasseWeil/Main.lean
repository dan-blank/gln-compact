import Reciprocity.FontaineMazur.Automorphy.HasseWeil.BadPrimes
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.CongruenceSubgroups
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GammaFactorShape
import Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Reciprocity.FontaineMazur.Automorphy.GoodPrimes.Main
import Reciprocity.FontaineMazur.Character.Main

noncomputable section

open NumberField IsDedekindDomain Polynomial Filter

namespace FontaineMazurTheory

namespace Automorphy.HasseWeil

open Completion Completion.Equations Character Character.Euler Traces.Galois

section

variable {Ω : Type} [Field Ω] [CharZero Ω] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} {τ τ' : Gal(Ω/ℚ) → PadicAlgCl ℓ}

def IsComplete (σ : PadicAlgCl ℓ →+* ℂ) (bad : Finset ℕ) (w : ℕ) (τ : Gal(Ω/ℚ) → PadicAlgCl ℓ) : Prop :=
  ∃ (B : ℕ → Multiset ℂ) (N m : ℕ) (μ : Multiset ℂ) (ξ : ℂ → ℂ), τ 1 = μ.card ∧ IsBounded μ.card B ∧ IsExact σ bad w τ B ∧
    N ∈ Nat.factoredNumbers bad ∧ IsCompleted (eulerProduct (sums B)) N μ m ξ

theorem IsComplete.zero {σ : PadicAlgCl ℓ →+* ℂ} : IsComplete (Ω := Ω) σ bad w 0 :=
  ⟨0, 1, 0, 0, 1, by simp, ⟨by simp, by simp⟩, fun _ _ => by simp [sums], by simp [Nat.mem_factoredNumbers],
    Nat.cast_one (R := ℝ) ▸ IsCompleted.one.congr (by simp [eulerProduct, sums])⟩

variable [Borrowed] [IsGalois ℚ Ω] [IsAlgClosed Ω] (σ : PadicAlgCl ℓ ≃+* ℂ)

end

end Automorphy.HasseWeil

end FontaineMazurTheory
