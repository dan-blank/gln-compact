import Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.SupportAndBounds
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.LB
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem psi_nhds (hc : Continuous ψ) (hψ : ψ ≠ 1) : {x | ψ x = 1} ∈ 𝓝 (0 : Fv F v) := by
  obtain ⟨c, h, -⟩ := exists_conductor ψ hc hψ
  have hp := zpow_pos (residueCard_pos₃ v) c
  exact mem_of_superset ((isClopen_ball v _ hp.ne').isOpen.mem_nhds (by simpa using hp.le)) h
theorem psi_ne (hψ : ψ ≠ 1) : ∃ x, (ψ x : ℂ) ≠ 1 := by
  by_contra! e; exact hψ (AddChar.ext _ _ fun x => Subtype.ext (e x))
theorem lc_bd {K : Type} [TopologicalSpace K] [CompactSpace K] {X : Type} {u : K → X} (hu : IsLocallyConstant u)
    (P : X → ℝ → Prop) (hm : ∀ x C C', C ≤ C' → P x C → P x C') (h : ∀ k, ∃ C, P (u k) C) :
    ∃ C, ∀ k, P (u k) C := by
  choose f hf using fun x : Set.range u => show ∃ C, P x.1 C from x.2.choose_spec ▸ h _
  have := hu.range_finite.to_subtype
  obtain ⟨C, hC⟩ := (Set.finite_range f).bddAbove
  exact ⟨C, fun k => hm _ _ _ (hC ⟨_, rfl⟩) (hf ⟨_, k, rfl⟩)⟩
variable (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ))
end SymplecticTransfer.LB
