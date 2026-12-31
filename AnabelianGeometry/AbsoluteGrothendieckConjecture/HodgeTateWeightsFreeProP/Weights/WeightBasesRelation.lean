import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TateVanishing
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime] {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F]
  [TopologicalSpace F] (ρ : H0 →* MulAut F) (V : Subgroup F) (ψ : V →* ℂ_[p]ˣ)

theorem twisted_difference_eq_mul_smul_char_sub_one (σ : H0) (hkeep : ∀ u : F, ρ σ u ∈ V ↔ u ∈ V)
    (hchar : ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))
    (φ : V → ℂ_[p]) (hφ : φ ∈ crossedHomSubmodule p V ψ) (k : ℤ)
    (hB : twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ) :
    ∃ c : ℂ_[p], ∀ v : V, ∀ h : ρ σ (v : F) ∈ V,
      φ ⟨ρ σ (v : F), h⟩ - cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ v) =
        c * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) - 1) := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hB
  set t : V → ℂ_[p] := fun v => φ ⟨ρ σ (v : F), (hkeep _).2 v.2⟩ -
    cyclotomicCharPow p (σ : padicInertiaSubgroup p) k * ((σ : padicInertiaSubgroup p) • φ v) with htdef
  have ht : ∀ v, t v = c * ((ψ v : ℂ_[p]) - 1) := by
    intro v
    have := congrFun hc v
    simp only [Pi.smul_apply, smul_eq_mul, twistedEquivarianceDefect, dif_pos ((hkeep _).2 v.2)] at this
    rw [htdef]
    exact this.symm
  have hcr : ∀ v w : V, t (v * w) = t v + (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) * t w := by
    intro v w
    have hm : (⟨ρ σ ((v * w : V) : F), (hkeep _).2 (v * w).2⟩ : V) =
        ⟨ρ σ (v : F), (hkeep _).2 v.2⟩ * ⟨ρ σ (w : F), (hkeep _).2 w.2⟩ :=
      Subtype.ext (by simp [map_mul])
    simp only [htdef, hm, hφ.2, hchar, inertia_smul_add, padicInertia_smul_mul]
    ring
  by_cases hall : ∀ w : V, (ψ w : ℂ_[p]) = 1
  · refine ⟨0, fun v h => ?_⟩
    have := ht v
    rw [hall v, sub_self, mul_zero] at this
    rw [zero_mul]
    exact this
  · push Not at hall
    obtain ⟨w0, hw0⟩ := hall
    refine ⟨c, fun v h => ?_⟩
    have e1 := hcr v w0
    rw [ht, ht, ht, map_mul, Units.val_mul] at e1
    have e2 : (c * (ψ v : ℂ_[p])) * ((ψ w0 : ℂ_[p]) - 1) =
        (c * ((σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]))) * ((ψ w0 : ℂ_[p]) - 1) := by
      linear_combination e1
    have e3 := mul_right_cancel₀ (sub_ne_zero.2 hw0) e2
    have := ht v
    rw [htdef] at this
    simp only at this
    rw [this]
    linear_combination e3

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
