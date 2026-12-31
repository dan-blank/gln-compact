import AnabelianGeometry.Foundations.Curves.AffineCurves.Defs
import AnabelianGeometry.Foundations.Valuations.FrobeniusElements.Existence
import AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReductionPlaces.ResidueFactorisation
import AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.AdjustmentLemmas
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact

noncomputable section

namespace PadicSections
namespace G
namespace ComapCoprimePartFixed

open AffineCurveCorrespondences

variable {K : Type} [Field K]

theorem comap_top (F : IntermediateField K (HE.Cl K)) :
    (⊤ : ValuationSubring (HE.Cl K)).comap (algebraMap F (HE.Cl K)) = ⊤ := by
  ext x; simp

theorem comap_ne_top (F : IntermediateField K (HE.Cl K)) (w : ValuationSubring (HE.Cl K)) (hw : w ≠ ⊤) :
    w.comap (algebraMap F (HE.Cl K)) ≠ ⊤ := by
  have : Algebra.IsIntegral K (HE.Cl K) := inferInstance
  have : Algebra.IsIntegral F (HE.Cl K) := Algebra.IsIntegral.tower_top K
  exact comap_ne_top_of_isIntegral w hw

theorem val_keep (g : HE.GK K) (w : ValuationSubring (HE.Cl K)) (hg : ∀ a, g a ∈ w ↔ a ∈ w) (x : HE.Cl K)
    (hx : w.valuation x < 1) : w.valuation (g x) < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have h1 : g x ≠ 0 := by simpa using h0
  rw [valuation_lt_one_iff_inv_not_mem _ h0] at hx
  rw [valuation_lt_one_iff_inv_not_mem _ h1, ← map_inv₀, hg]
  exact hx

theorem fr_mul_inert (p : ℕ) {g i : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n)
    (hi : HE.InertAt i w) : HE.Fr p (g * i) w n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.2.1, hi.1]
  · rw [AlgEquiv.mul_apply]
    have he : g (i a) - a ^ p ^ n = g (i a - a) + (g a - a ^ p ^ n) := by rw [map_sub]; ring
    rw [he]
    exact Valuation.map_add_lt _ (val_keep g w hg.2.1 _ (hi.2 a ha)) (hg.2.2 a ha)

theorem mem_act (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (a : HE.Cl K) :
    a ∈ HE.act σ w ↔ σ⁻¹ a ∈ w := Iff.rfl

theorem val_act (σ : HE.GK K) (w : ValuationSubring (HE.Cl K)) (x : HE.Cl K) :
    (HE.act σ w).valuation x < 1 ↔ w.valuation (σ⁻¹ x) < 1 :=
  valuation_comap_ringHom_lt_one_iff _ w x

theorem inert_conj (σ : HE.GK K) {i : HE.GK K} {w : ValuationSubring (HE.Cl K)} (hi : HE.InertAt i w) :
    HE.InertAt (σ * i * σ⁻¹) (HE.act σ w) := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply, hi.1]
  · rw [val_act, map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply]
    exact hi.2 _ ha

theorem fr_conj (p : ℕ) (σ : HE.GK K) {g : HE.GK K} {w : ValuationSubring (HE.Cl K)} {n : ℕ} (hg : HE.Fr p g w n) :
    HE.Fr p (σ * g * σ⁻¹) (HE.act σ w) n := by
  refine ⟨hg.1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply, hg.2.1]
  · rw [val_act, map_sub, map_pow, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← AlgEquiv.mul_apply σ⁻¹ σ, inv_mul_cancel,
      AlgEquiv.one_apply]
    exact hg.2.2 _ ha

theorem pow_fix (m : ℕ) {k : Type} [Monoid k] (c : k) (hc : c ^ m = 1) (n : ℕ) (hn : n ≡ 1 [MOD m]) :
    c ^ n = c := by
  have key : ∀ t, c ^ t = c ^ (t % m) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t m, pow_add, pow_mul, hc, one_pow, one_mul]
  rw [key n, hn, ← key 1, pow_one]

end ComapCoprimePartFixed
end G
end PadicSections
