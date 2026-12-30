module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Statements.Family
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds

open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities

namespace GridWith

variable {τ ι : Type}

def split (H : MvPolynomial (τ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial τ ℤ) :=
  sumAlgEquiv ℤ ι τ (rename Sum.swap H)

theorem coeff_coeff_split (H : MvPolynomial (τ ⊕ ι) ℤ) (μ : ι →₀ ℕ) (ν : τ →₀ ℕ) :
    ((split H).coeff μ).coeff ν = H.coeff (ν.sumElim μ) := by
  rw [split, coeff_coeff_sumAlgEquiv_apply_apply_apply, ← Finsupp.mapDomain_swap_sumElim,
    coeff_rename_mapDomain _ Sum.swap_leftInverse.injective]

theorem bounded_coeff_split {r : ℕ} {H : MvPolynomial (τ ⊕ ι) ℤ} (hH : Bounded r H) (μ : ι →₀ ℕ) :
    Bounded r ((split H).coeff μ) := by
  classical
  have hinj : ∀ ν₁ ∈ ((split H).coeff μ).support, ∀ ν₂ ∈ ((split H).coeff μ).support,
      ν₁.sumElim μ = ν₂.sumElim μ → ν₁ = ν₂ := by
    intro ν₁ _ ν₂ _ he
    ext t
    simpa using DFunLike.congr_fun he (Sum.inl t)
  constructor
  · rw [totalDegree]
    refine Finset.sup_le fun ν hν => ?_
    have hne : H.coeff (ν.sumElim μ) ≠ 0 := by
      rw [← coeff_coeff_split]
      exact mem_support_iff.1 hν
    have h := le_totalDegree (mem_support_iff.2 hne)
    rw [Finsupp.sum_sumElim] at h
    exact le_trans (Nat.le_add_right _ _) (h.trans hH.1)
  · calc ∑ ν ∈ ((split H).coeff μ).support, (((split H).coeff μ).coeff ν).natAbs
        = ∑ ν ∈ ((split H).coeff μ).support, (H.coeff (ν.sumElim μ)).natAbs := by
          simp only [coeff_coeff_split]
      _ = ∑ m ∈ ((split H).coeff μ).support.image (fun ν => ν.sumElim μ), (H.coeff m).natAbs :=
          (Finset.sum_image (f := fun m => (H.coeff m).natAbs) hinj).symm
      _ ≤ ∑ m ∈ H.support, (H.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.1 hm
          rw [mem_support_iff, ← coeff_coeff_split]
          exact mem_support_iff.1 hν
      _ ≤ 2 ^ r := hH.2

theorem totalDegree_split_le (H : MvPolynomial (τ ⊕ ι) ℤ) : (split H).totalDegree ≤ H.totalDegree := by
  rw [totalDegree]
  refine Finset.sup_le fun μ hμ => ?_
  obtain ⟨ν, hν⟩ : ∃ ν, ((split H).coeff μ).coeff ν ≠ 0 := by
    by_contra h
    push Not at h
    exact mem_support_iff.1 hμ (MvPolynomial.ext _ _ fun ν => by simpa using h ν)
  rw [coeff_coeff_split] at hν
  have h := le_totalDegree (mem_support_iff.2 hν)
  rw [Finsupp.sum_sumElim] at h
  exact le_trans (Nat.le_add_left _ _) h

theorem totalDegree_map_le {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  exact Finset.sup_le fun m hm => le_totalDegree (support_map_subset f p hm)

end GridWith

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds
