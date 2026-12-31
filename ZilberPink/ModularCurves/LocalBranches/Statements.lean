import Mathlib
import ZilberPink.ModularCurves.Defs
import AbelianVarieties.IsogenyEstimate.Defs
import AbelianVarieties.IsogenyEstimate.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P

open Filter Topology UpperHalfPlane Metric ModularForm
open scoped MatrixGroups

noncomputable section

abbrev G0 : Type := Germ (𝓝 (0 : ℂ)) ℂ

def O : Subring G0 where
  carrier := {f | ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ (g : G0) = f}
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, hg.mul hh, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g + h, hg.add hh, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨-g, hg.neg, rfl⟩

def ev : O →+* ℂ := Germ.valueRingHom.comp O.subtype

def tG : O := ⟨((fun t => t : ℂ → ℂ) : G0), ⟨fun t => t, analyticAt_id, rfl⟩⟩

theorem tendsto_pow_zero (e : ℕ+) : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℂ => t ^ (e : ℕ)) (𝓝 0) (𝓝 ((0 : ℂ) ^ (e : ℕ))) :=
    (continuous_pow (e : ℕ)).tendsto 0
  rwa [zero_pow (PNat.ne_zero e)] at h

def ramG (e : ℕ+) : G0 →+* G0 where
  toFun f := f.compTendsto (fun t : ℂ => t ^ (e : ℕ)) (tendsto_pow_zero e)
  map_one' := rfl
  map_mul' f g := Germ.inductionOn₂ f g fun _ _ => rfl
  map_zero' := rfl
  map_add' f g := Germ.inductionOn₂ f g fun _ _ => rfl

def ram (e : ℕ+) : O →+* O :=
  ((ramG e).comp O.subtype).codRestrict O (by
    rintro ⟨_, g, hg, rfl⟩
    refine ⟨g ∘ fun t : ℂ => t ^ (e : ℕ), AnalyticAt.comp_of_eq hg (analyticAt_id.pow _) ?_, ?_⟩
    · simp [PNat.ne_zero e]
    · exact (Germ.coe_compTendsto g (tendsto_pow_zero e)).symm)

def fn (f : O) : ℂ → ℂ := Quotient.out (f : G0)

theorem localParameter_ne_zero : tG ≠ 0 := by
  intro h
  have h1 : ((fun t : ℂ => t : ℂ → ℂ) : G0) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : G0) :=
    congrArg Subtype.val h
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h1)
  obtain ⟨t, ht, ht'⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ht' (Set.mem_singleton_iff.mpr ht)

def P3a : Prop :=
  ∀ h y : O, h ≠ 0 → ev h = 0 → ev y = 0 →
    ∃ (m : ℕ+) (ψ : O), ev ψ = 0 ∧ (fun s => fn h (fn ψ s)) =ᶠ[𝓝 0] fn (ram m y)

def P3b : Prop :=
  ∀ a b : O, b ≠ 0 → ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : O),
    (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ Y0 : ℝ, ∀ u : ℂ, Y0 ≤ u.im →
      fn a (ee u ^ ((e * m : ℕ+) : ℕ)) / fn b (ee u ^ ((e * m : ℕ+) : ℕ)) =
        modularJComplex₂ ((e' : ℂ) * u + fn φ (ee u))

def P3 : Prop := P3a ∧ P3b

end

end ZilberPinkModularCurves.P
