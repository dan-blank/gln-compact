import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
import Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
open NumberField IsDedekindDomain Matrix MeasureTheory Filter LocalFactorsTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.SphericalLaurentFactors
open AdelicSymplecticBasics
open LocalZetaIntegrals
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
section
variable {v : Pf F S0} (ℒ) (𝒲 : Submodule ℂ (Sp n (Fv F v.1) → ℂ)) (𝔣 : Fam n v.1)
theorem liL : Laurent (qv v.1) fun z : 𝔣.Z => iL ℒ 𝒲 𝔣 fun i => z i + 1 / 2 :=
  LC.laurent_finset_prod₂ _ fun i _ => lpoly (lq (one_lt_residueCard₇ _) i (-1) (-(1 / 2)) fun z => by push_cast; ring) _
theorem lgD : Laurent (qv v.1) (gD ℒ 𝒲 𝔣) :=
  LC.laurent_finset_prod₂ _ fun i _ => lpoly (lq (one_lt_residueCard₇ _) i 1 (-(1 / 2)) fun z => by push_cast; ring) _
theorem laurent_epsilon_shift_half : Laurent (qv v.1) fun z : 𝔣.Z => eps ℒ 𝒲 𝔣 fun i => z i + 1 / 2 :=
  LC.laurent_finset_prod₂ _ fun i _ => (Laurent.const _).mul (lq (one_lt_residueCard₇ _) i (-(ℒ v 𝒲 𝔣.β i (𝔣.δ i)).k)
    (-((ℒ v 𝒲 𝔣.β i (𝔣.δ i)).k * (1 / 2))) fun z => by push_cast; ring)
theorem lgN : Laurent (qv v.1) (gN ℒ 𝒲 𝔣) := (laurent_epsilon_shift_half ℒ 𝒲 𝔣).mul (liL ℒ 𝒲 𝔣)
end
variable {σ : Submodule ℂ (GA F S0 n → ℂ)} {𝒲 : WMs S0 n}
theorem basic (hb : LBasic ψ m σ0 ℒ) (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {v} (𝔣 : Fam n v.1) :
    (∀ z, eps ℒ (𝒲 v) 𝔣 z ≠ 0) ∧ NonzeroOnDiagonalLines (gN ℒ (𝒲 v) 𝔣) ∧ NonzeroOnDiagonalLines (gD ℒ (𝒲 v) 𝔣) := by
  have hq := one_lt_residueCard₇ v.1
  obtain ⟨θ, -, h⟩ := hb σ 𝒲 h1 h2 v
  have e : ∀ z, eps ℒ (𝒲 v) 𝔣 z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (h _ i _).1 (q_ne hq _)
  refine ⟨e, nonzeroOnDiagonalLines_mul hq (laurent_epsilon_shift_half ℒ _ 𝔣) (liL ℒ _ 𝔣) (fun _ => ⟨0, e _⟩) (nonzeroOnDiagonalLines_prod hq _
    (fun i => lpoly (lq hq i (-1) (-(1 / 2)) fun z => by push_cast; ring) _) fun i _ =>
      nonzeroOnDiagonalLines_polynomial_eval hq ((h _ i _).2.1 _ (Or.inl rfl)).1 fun z₀ w => ⟨-w - z₀ i - 1 / 2, by ring⟩), ?_⟩
  unfold gD iLd
  exact nonzeroOnDiagonalLines_prod hq _ (fun i => lpoly (lq hq i 1 (-(1 / 2)) fun z => by push_cast; ring) _) fun i _ =>
      nonzeroOnDiagonalLines_polynomial_eval hq ((h _ i _).2.1 _ (Or.inr rfl)).1 fun z₀ w => ⟨w - z₀ i + 1 / 2, by ring⟩
end SymplecticTransfer.SphericalLaurentFactors
