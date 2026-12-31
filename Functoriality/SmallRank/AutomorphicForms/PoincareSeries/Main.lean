import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.PureTensorContourShift
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.UnipotentHaarMeasure
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.AbstractUnfolding
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
variable {κ b0 : ℝ} {σ0 : Sigma0 F S0 n κ} {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n}
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ : Subgroup H}
  {𝒩 : Set (Subgroup H)} {μ : Measure H} {D : Set H}
theorem eLp_star (f : H → ℂ) (μ : Measure H) : eLpNorm (star f) 2 μ = eLpNorm f 2 μ :=
  eLpNorm_star
theorem C2_star {φ : H → ℂ} (h : φ ∈ C2 Γ 𝒩 μ D) : star φ ∈ C2 Γ 𝒩 μ D := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.star, fun γ hγ g => by simp [h2 γ hγ g], h3.star, fun U hU ν E hq g => ?_⟩
  have := congrArg (starRingEnd ℂ) (h4 U hU ν E hq g)
  rwa [← integral_conj, map_zero] at this
def cj (σ : Submodule ℂ (H → ℂ)) : Submodule ℂ (H → ℂ) where
  carrier := {φ | star φ ∈ σ}
  zero_mem' := by simp
  add_mem' := fun a b => by simpa [star_add] using σ.add_mem a b
  smul_mem' := fun c φ a => by simpa [star_smul] using σ.smul_mem (star c) a
theorem mem_conjSubmodule₃ {σ : Submodule ℂ (H → ℂ)} {φ} : φ ∈ cj σ ↔ star φ ∈ σ := Iff.rfl
theorem conjSubmodule_conjSubmodule (σ : Submodule ℂ (H → ℂ)) : cj (cj σ) = σ := by ext; simp [mem_conjSubmodule₃]
theorem conjSubmodule_bot : cj (⊥ : Submodule ℂ (H → ℂ)) = ⊥ := by ext; simp [mem_conjSubmodule₃]
theorem closedInv_cj {σ} (h : ClosedInv Γ 𝒩 μ D σ) : ClosedInv Γ 𝒩 μ D (cj σ) := by
  refine ⟨fun φ hφ => star_star φ ▸ C2_star (h.1 hφ), fun g φ hφ => h.2.1 g _ hφ, fun φ hφ ha =>
    h.2.2 _ (C2_star hφ) fun ε hε => ?_⟩
  obtain ⟨φ', h1, h2⟩ := ha ε hε
  exact ⟨star φ', h1, by rwa [← star_sub, eLp_star]⟩
theorem cuspRep_cj {σ} (h : CuspRep Γ 𝒩 μ D σ) : CuspRep Γ 𝒩 μ D (cj σ) := by
  refine ⟨closedInv_cj h.1, fun e => h.2.1 (by rw [← conjSubmodule_conjSubmodule σ, e, conjSubmodule_bot]), fun σ' hle hc => ?_⟩
  rcases h.2.2 (cj σ') (fun φ hφ => by simpa [mem_conjSubmodule₃] using hle hφ) (closedInv_cj hc) with e | e
  · left; rw [← conjSubmodule_conjSubmodule σ', e, conjSubmodule_bot]
  · right; rw [← e, conjSubmodule_conjSubmodule]
theorem C2_sub [IsTopologicalGroup H] [BorelSpace H] [T2Space H] {A B : H → ℂ} (hA : A ∈ C2 Γ 𝒩 μ D)
    (hB : B ∈ C2 Γ 𝒩 μ D) : A - B ∈ C2 Γ 𝒩 μ D := by
  refine ⟨hA.1.sub hB.1, fun γ hγ g => by simp [hA.2.1 γ hγ g, hB.2.1 γ hγ g], hA.2.2.1.sub hB.2.2.1,
    fun U hU ν E hq g => ?_⟩
  obtain ⟨K, hK, hE⟩ := hq.2.2.2
  have := hq.1
  have i : ∀ f : H → ℂ, Continuous f → IntegrableOn (fun u : U => f (u.1 * g)) E ν := fun f hf =>
    ((hf.comp (continuous_subtype_val.mul continuous_const)).continuousOn.integrableOn_compact hK).mono_set hE
  simp only [Pi.sub_apply]
  rw [integral_sub (i A hA.1) (i B hB.1), hA.2.2.2 U hU ν E hq g, hB.2.2.2 U hU ν E hq g, sub_zero]
theorem pair_dense {μ : Measure H} {A φ : H → ℂ} (hA : MemLp A 2 μ) (hφ : MemLp φ 2 μ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ φ', MemLp φ' 2 μ ∧ eLpNorm (φ - φ') 2 μ < ENNReal.ofReal ε ∧
      ∫ g, A g * φ' g ∂μ = 0) : ∫ g, A g * φ g ∂μ = 0 := by
  have key : ∀ f (hf : MemLp f 2 μ), ∫ g, A g * f g ∂μ = inner ℂ (hA.star.toLp _) (hf.toLp f) := fun f hf => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hA.star.coeFn_toLp, hf.coeFn_toLp] with g h1 h2
    simp [h1, h2, mul_comm]
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨φ', h1, h2, h3⟩ := h (ε / (‖hA.star.toLp _‖ + 1)) (by positivity)
  rw [key φ' h1] at h3
  rw [key φ hφ, ← sub_zero (inner ℂ _ _), ← h3, ← inner_sub_right, ← MemLp.toLp_sub, zero_add]
  refine (norm_inner_le_norm _ _).trans ?_
  have h4 : ‖(hφ.sub h1).toLp _‖ ≤ ε / (‖hA.star.toLp _‖ + 1) := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) h2.le
  rw [le_div_iff₀ (by positivity)] at h4
  nlinarith [norm_nonneg ((hφ.sub h1).toLp _)]
end abs
end SymplecticTransfer.AbstractUnfolding
end
end
