import Mathlib
import ZilberPink.Tori.Defs
import ZilberPink.Modular.AxSchanuel.Rank


namespace ZilberPinkTori.P3

open ZilberPinkModular.S.R1Rank AlgebraicIndependent

noncomputable section

theorem rk_range_ne_top {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ZilberPinkModular.rk C (Set.range x) ≠ ⊤ :=
  ne_top_of_le_ne_top (Set.finite_range x).encard_lt_top.ne
    ((AlgebraicIndependent.matroid C F).eRk_le_encard _)

theorem coe_trdeg_eq_rank_range {C F ι : Type} [Field C] [Field F] [Algebra C F] [Finite ι] (x : ι → F) :
    ((ZilberPinkTori.td C x : ℕ) : ℕ∞) = ZilberPinkModular.rk C (Set.range x) :=
  ENat.coe_toNat (rk_range_ne_top x)

theorem exists_transcendenceBasis_subfamily : ∀ (C E ι : Type) [Field C] [Field E] [Algebra C E] [Fintype ι] (x : ι → E),
    ∃ I : Finset ι, I.card = ZilberPinkTori.td C x ∧ AlgebraicIndependent C (fun i : I => x i) ∧
      ∀ i, IsAlgebraic (IntermediateField.adjoin C (Set.range fun i : I => x i)) (x i) := by
  intro C E ι _ _ _ _ x
  classical
  obtain ⟨I, hI⟩ := ((AlgebraicIndependent.matroid C E).comap x).exists_isBasis' Set.univ
  have hfin : I.Finite := Set.toFinite I
  rw [← hfin.coe_toFinset] at hI
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · have h1 := hI.encard_eq_eRk
    rw [Matroid.eRk_comap, Set.image_univ, Set.encard_coe_eq_coe_finsetCard] at h1
    have h2 : ((hfin.toFinset.card : ℕ) : ℕ∞) = ((ZilberPinkTori.td C x : ℕ) : ℕ∞) := by
      rw [coe_trdeg_eq_rank_range]; exact h1
    exact_mod_cast h2
  · exact (comap_indep_iff' (C := C) x _).1 hI.indep
  · intro i
    have hi : i ∈ ((AlgebraicIndependent.matroid C E).comap x).closure (hfin.toFinset : Set ι) := by
      rw [hI.closure_eq_closure]
      exact ((AlgebraicIndependent.matroid C E).comap x).subset_closure Set.univ (by simp)
        (Set.mem_univ i)
    rw [Matroid.comap_closure_eq, Set.mem_preimage, ZilberPinkModular.S.R1Rank.mem_closure_iff] at hi
    have hr : (Set.range fun i : hfin.toFinset => x i) = x '' (hfin.toFinset : Set ι) := by
      ext z; simp
    rw [hr]; exact hi

end

end ZilberPinkTori.P3
