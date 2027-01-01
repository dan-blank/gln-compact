import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Statement
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker

noncomputable section

open Function

namespace ArtinSoluble.D.ChartCoefficients

open Lines C.Gal Selmer
open Z (Coords binom)

local instance completeNoetherianLocalRing {p : ℕ} [Fact p.Prime] : CA.IsCNL ℤ_[p] := {}

variable {p : ℕ} [Fact p.Prime] {K M : LimitField p} {S T Z : Set (Place p)} {z : Place p} {O B ι σ : Type} [CommRing O] [CommRing B]
  [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {Q : σ → Marked p}

instance (Λ : C.BigChar M S) : IsLocalHom (algebraMap ℤ_[p] Λ.A) :=
  ((IsLocalRing.local_hom_TFAE _).out 1 4).2 (by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]; exact Λ.rep.p_mem)

def expo (J : Finset σ) : σ ⊕ σ →₀ ℕ := ∑ i ∈ J, .single (.inl i) 1 + ∑ i ∈ Jᶜ, .single (.inr i) 1

@[simp] theorem exponent_inl_eq_ite (J : Finset σ) (i) : expo J (.inl i) = if i ∈ J then 1 else 0 := by simp [expo, Finsupp.single_apply]
@[simp] theorem exponent_inr_eq_ite (J : Finset σ) (i) : expo J (.inr i) = if i ∈ Jᶜ then 1 else 0 := by simp [expo, Finsupp.single_apply]

section

open MvPowerSeries

theorem choose_single (a : σ) (m : σ →₀ ℕ) :
    (m.prod fun i k => Ring.choose ((Pi.single a 1 : σ → ℤ_[p]) i) k) = coeff m (1 + X a : MvPowerSeries σ ℤ_[p]) := by
  obtain rfl | h0 := eq_or_ne m 0; · simp
  obtain rfl | h1 := eq_or_ne m (.single a 1); · simp [coeff_one]
  rw [map_add, coeff_one, coeff_X, if_neg h0, if_neg h1, add_zero]
  obtain ⟨i, hi⟩ : ∃ i, (if i = a then 1 else 0) < m i := by
    by_contra! h
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h0
    obtain ⟨j, hj⟩ := DFunLike.ne_iff.1 h1
    rw [Finsupp.single_apply] at hj; rw [Finsupp.zero_apply] at hi
    have := h i; have := h j; grind
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt hi)) ?_
  have := Ring.choose_natCast (R := ℤ_[p]) (if i = a then 1 else 0) (m i)
  rw [Nat.choose_eq_zero_of_lt hi] at this
  simpa [Pi.single_apply] using this

end

end ArtinSoluble.D.ChartCoefficients
