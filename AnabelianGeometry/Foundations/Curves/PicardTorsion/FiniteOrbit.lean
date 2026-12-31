import Mathlib
import AnabelianGeometry.Foundations.Curves.PicardTorsion.Part01

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

theorem ringEquiv_pow_apply_eq_iterate₂ {F : Type} [Field F] (σ : F ≃+* F) (N : ℕ) (x : F) : (σ ^ N) x = (⇑σ)^[N] x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, Function.iterate_succ_apply, ← ih]
    rfl

theorem finite_orbit_of_ringEquiv_pow_fixes {F : Type} [Field F] (σ : F ≃+* F) (x : F) (N : ℕ) (hN : 0 < N)
    (hx : (σ ^ N) x = x) : {y | ∃ m : ℕ, (⇑σ)^[m] x = y}.Finite := by
  have hper : Function.IsPeriodicPt (⇑σ) N x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← ringEquiv_pow_apply_eq_iterate₂]; exact hx
  refine ((Set.finite_Iio N).image fun m => (⇑σ)^[m] x).subset ?_
  rintro y ⟨m, rfl⟩
  exact ⟨m % N, Nat.mod_lt _ hN, hper.iterate_mod_apply m⟩

end PadicSections.G.ArtinSchreierPicard
