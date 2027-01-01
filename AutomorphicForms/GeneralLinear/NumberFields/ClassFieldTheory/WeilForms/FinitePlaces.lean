import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter RamanujanSelberg Topology
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open Automorphic (IsChar)
open Automorphic.Curve (extend)

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open QuaternionForms (WeilGroup)

namespace Loc
variable {E : Type} [Field E] [NumberField E] {p : Nat.Primes} {t : E →+* PadicAlgCl p} {v : Pl E}

def O (v : Pl E) : Subgroup (IC E) where
  carrier := (fun u => (atFin v u : IC E)) '' {u | ‖u.val‖ = 1}
  one_mem' := ⟨1, by simp, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by simp_all, by simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a⁻¹, by simp_all, by simp⟩
theorem isClosed_O : IsClosed (O v : Set (IC E)) := (SteinbergRankThree.isClosedEmbedding_atFin v).isClosedMap _ (isClosed_eq Units.continuous_val.norm continuous_const)

theorem units (h : PlaceOf t v) (d : ℕ) (c : IC E) : (∃ u : (v.adicCompletion E)ˣ, c = (atFin v u : IC E) ∧ ‖u.val‖ = (((p : ℕ) : ℝ) ^ d)⁻¹) ↔
    ∃ k, d = primeDegreeK v * k ∧ c / primeClass v ^ k ∈ O v := by
  have n : (GaussianFoundations.Ideles.pnorm v : ℝ) = ((p : ℕ) : ℝ) ^ primeDegreeK v := by exact_mod_cast DecompositionGroups₂.norm_eq h
  have p1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.2.one_lt
  constructor
  · rintro ⟨u, rfl, hu⟩
    obtain ⟨m, hm⟩ := GaussianFoundations.Ideles.exists_norm_eq_zpow u.ne_zero
    rw [hu, n, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_mul, zpow_right_inj₀ (by positivity) p1.ne'] at hm
    obtain ⟨k, rfl⟩ : primeDegreeK v ∣ d := Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨m, hm⟩)
    obtain ⟨w, hw, e⟩ := SteinbergRankThree.exists_atFin_eq_pow (a := u) (n := k) (by rw [hu, n, pow_mul, inv_pow])
    exact ⟨k, rfl, w, hw, by simp [e, primeClass]⟩
  · rintro ⟨k, rfl, w, hw, e⟩
    obtain ⟨u, hu, this⟩ : ∃ u, atFin v u = GaussianFoundations.Ideles.primeIdele v ∧ ‖u.val‖ = (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ := ⟨_, rfl, GaussianFoundations.Ideles.norm_uniformiser v⟩
    refine ⟨w * u ^ k, ?_, by rw [Units.val_mul, norm_mul, hw, Units.val_pow_eq_pow_val, norm_pow, this, n, one_mul, pow_mul, inv_pow]⟩
    rw [← eq_div_iff_mul_eq'.1 e]
    simp [hu, primeClass]

def dg (t : E →+* PadicAlgCl p) : CompletionLanglandsSubgroup t →* Multiplicative ℤ := MonoidHom.mk' (fun g => g.1.1.1.2) fun _ _ => rfl

end Loc

end GeneralLinearForms.WeilForms
