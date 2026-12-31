import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.FittingIdeal
import ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.OfDivisibility
import ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.BigCohenMacaulay

namespace ArtinSoluble.R.Main

open IsLocalRing Iwasawa

section Ring

variable (R A : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [CA.IsBigCM R A]

abbrev nn : Ideal A := (maximalIdeal R).map (algebraMap R A)

theorem nn_complete : IsAdicComplete (nn R A) A :=
  (IsAdicComplete.map_algebraMap_iff _ _).2 (CA.IsBigCM.complete R A)

theorem nn_ne_top : nn R A ≠ ⊤ := CA.IsBigCM.map_ne_top A (maximalIdeal.isMaximal R).ne_top

theorem p_mem_nn (p : ℕ) [PComplete p R] : (p : A) ∈ nn R A := by
  simpa only [map_natCast] using Ideal.mem_map_of_mem (algebraMap R A) (PComplete.mem_maximalIdeal p R)

theorem nn_nilpotent (a : A ⧸ nn R A) (h : ¬ IsUnit a) : IsNilpotent a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := CA.IsBigCM.pow_mem R a fun hu => h (hu.map _)
  exact ⟨n, by rwa [← map_pow, Ideal.Quotient.eq_zero_iff_mem]⟩

theorem algebraMap_injective_bigCohenMacaulay [IsDomain R] : Function.Injective (algebraMap R A) := by
  have := CA.IsBigCM.isLocalRing R A
  refine (injective_iff_map_eq_zero _).2 fun a ha => by_contra fun h => one_ne_zero (α := A) ?_
  exact CA.IsBigCM.isSMulRegular A h (by simp [Algebra.smul_def, ha])

end Ring

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {A : Type} [CommRing A] {n : ℕ} {lam : ℤ_[p]ˣ}

end ArtinSoluble.R.Main
