import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.LieTheorem

open LieAlgebra LieModule Module Function
open scoped TensorProduct

namespace Science.PhysicalSymmetry.Malcev

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

theorem lie_self_eq [HasTrivialRadical K L] (I : LieIdeal K L) : ⁅I, I⁆ = I := by
  have c := LieIdeal.isCompl_killingCompl ⁅I, I⁆
  have h : I ⊓ LieIdeal.killingCompl K L ⁅I, I⁆ = ⊥ := by
    suffices IsLieAbelian ↥(I ⊓ LieIdeal.killingCompl K L ⁅I, I⁆) from IsKilling.ideal_eq_bot_of_isLieAbelian _
    rw [LieSubmodule.lie_abelian_iff_lie_self_eq_bot, ← le_bot_iff, ← c.inf_eq_bot]
    exact le_inf (LieSubmodule.mono_lie inf_le_left inf_le_left)
      ((LieSubmodule.lie_le_right _ _).trans inf_le_right)
  conv_rhs => rw [← inf_top_eq I, ← c.sup_eq_top, inf_comm, sup_inf_assoc_of_le _ (LieSubmodule.lie_le_left I I),
    inf_comm, h, sup_bot_eq]

section Module

variable {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]

theorem lie_eq_zero_of_traceForm [HasTrivialRadical K L] {x : L} (hx : ∀ y, traceForm K L W x y = 0) (w : W) :
    ⁅x, w⁆ = 0 := by
  let I : LieIdeal K L := InvariantForm.orthogonal _ (traceForm_lieInvariant K L W) ⊤
  have mem {y} : y ∈ I ↔ ∀ z, traceForm K L W y z = 0 := by
    simp [I, InvariantForm.mem_orthogonal, traceForm_comm K L W y]
  have h0 : traceForm K I W = 0 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    exact mem.1 ha b
  have h1 := isNilpotent_derivedSeries_of_traceForm_eq_zero h0
  have h2 : LieModule.IsNilpotent I W := by
    rw [isNilpotent_iff_forall' (R := K)] at h1 ⊢
    rintro ⟨a, ha⟩
    refine h1 ⟨⟨a, ha⟩, ?_⟩
    rw [LieIdeal.derivedSeries_eq_derivedSeriesOfIdeal_comap, LieIdeal.mem_comap, derivedSeriesOfIdeal_succ,
      derivedSeriesOfIdeal_zero, lie_self_eq]
    exact ha
  obtain ⟨n, hn⟩ := IsNilpotent.nilpotent K I W
  have h3 : I.lcs W n = ⊥ := by
    rw [← LieSubmodule.toSubmodule_inj, LieIdeal.coe_lcs_eq, hn]; rfl
  have h4 (m k : ℕ) : ⁅I, I.lcs W k⁆ ≤ I.lcs W (k + m + 1) := by
    induction m generalizing k with
    | zero => simp
    | succ m ih =>
      rw [LieSubmodule.lie_le_iff]
      intro a ha v hv
      rw [← lie_self_eq I, ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at ha
      induction ha using Submodule.span_induction with
      | zero => simp
      | add a b _ _ p q => rw [add_lie]; exact add_mem p q
      | smul c a _ p => rw [smul_lie]; exact (I.lcs W _).smul_mem c p
      | mem a ha =>
        obtain ⟨a, ha, b, hb, rfl⟩ := ha
        rw [lie_lie, ← add_assoc, LieIdeal.lcs_succ]
        exact sub_mem (LieSubmodule.lie_mem_lie ha (ih k (LieSubmodule.lie_mem_lie hb hv)))
          (LieSubmodule.lie_mem_lie hb (ih k (LieSubmodule.lie_mem_lie ha hv)))
  have := h4 n 0 (LieSubmodule.lie_mem_lie (mem.2 hx) (LieSubmodule.mem_top w))
  simpa [h3] using this

theorem exists_casimir [HasTrivialRadical K L] (h : ∃ (x : L) (w : W), ⁅x, w⁆ ≠ 0) :
    ∃ c : End K W, (∀ x, Commute (toEnd K L W x) c) ∧ ¬ IsNilpotent c ∧
      ∀ f : Dual K W, (∀ (x : L) w, f ⁅x, w⁆ = 0) → ∀ w, f (c w) = 0 := by
  classical
  let B := traceForm K L W
  obtain ⟨J, hJ⟩ := (LinearMap.ker B).exists_isCompl
  have hn : (B.restrict J).Nondegenerate :=
    LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker ⟨traceForm_comm K L W⟩ hJ.symm
  let e := finBasis K J
  let f := (B.restrict J).dualBasis hn e
  let ρ := toEnd K L W
  have fe (i j) : B (f i) (e j) = if j = i then 1 else 0 := LinearMap.BilinForm.apply_dualBasis_left hn e i j
  have split (x : L) : ∃ y : J, ρ x = ρ y ∧ ∀ z, B x z = B y z := by
    obtain ⟨k, hk, y, hy, rfl⟩ := Submodule.mem_sup.1 (hJ.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have : ρ k = 0 := LinearMap.ext (lie_eq_zero_of_traceForm fun z => congr($(LinearMap.mem_ker.1 hk) z))
    exact ⟨⟨y, hy⟩, by simp [this], by simp [LinearMap.mem_ker.1 hk]⟩
  have h1 (x : L) : ρ x = ∑ j, B (f j) x • ρ (e j) := by
    obtain ⟨y, hy, hz⟩ := split x
    have (j : Fin _) : B (f j) x = e.repr y j := by
      rw [traceForm_comm, hz, traceForm_comm]
      conv_lhs => rw [← e.sum_repr y]
      simp [-Basis.sum_repr, show ∀ i j, traceForm K L W (f i) (e j) = _ from fe]
    simp only [this, hy]
    conv_lhs => rw [← e.sum_repr y]
    simp [-Basis.sum_repr]
  have h2 (x : L) : ρ x = ∑ j, B x (e j) • ρ (f j) := by
    obtain ⟨y, hy, hz⟩ := split x
    have (j : Fin _) : B x (e j) = f.repr y j := by
      rw [hz]; exact (LinearMap.BilinForm.dualBasis_repr_apply hn e y j).symm
    simp only [this, hy]
    conv_lhs => rw [← f.sum_repr y]
    simp [-Basis.sum_repr]
  refine ⟨∑ i, ρ (e i) * ρ (f i), fun x => ?_, fun hc => ?_, fun g hg w => by simp [ρ, hg]⟩
  · rw [commute_iff_lie_eq, lie_sum]
    have (i : Fin _) : ⁅ρ x, ρ (e i) * ρ (f i)⁆ = ρ ⁅x, e i⁆ * ρ (f i) + ρ (e i) * ρ ⁅x, f i⁆ := by
      simp only [LieHom.map_lie, Ring.lie_def]; noncomm_ring
    refine (Finset.sum_congr rfl fun i _ => this i).trans ?_
    rw [Finset.sum_add_distrib, add_eq_zero_iff_eq_neg]
    conv_lhs => enter [2, i]; rw [h1 ⁅x, (e i : L)⁆, Finset.sum_mul]
    conv_rhs => enter [1, 2, i]; rw [h2 ⁅x, (f i : L)⁆]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum, B, traceForm_apply_lie_apply']
  · have t := (LinearMap.isNilpotent_trace_of_isNilpotent hc).eq_zero
    have : ∀ i, LinearMap.trace K W (ρ (e i) * ρ (f i)) = 1 := fun i => by
      simpa [B, traceForm_comm K L W (f i)] using! fe i i
    simp only [map_sum, this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at t
    obtain ⟨x, w, h⟩ := h
    have : IsEmpty (Fin (finrank K J)) := by rw [t]; infer_instance
    exact h (by simpa [ρ] using congr($(h1 x) w))

theorem exists_invariant [HasTrivialRadical K L] (f : Dual K W) (hf : ∀ (x : L) w, f ⁅x, w⁆ = 0) (h0 : f ≠ 0) :
    ∃ w, f w ≠ 0 ∧ ∀ x : L, ⁅x, w⁆ = 0 := by
  induction hn : finrank K W using Nat.strong_induction_on generalizing W with | _ n ih
  by_cases h : ∃ (x : L) (w : W), ⁅x, w⁆ ≠ 0
  swap
  · push Not at h
    obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h0
    exact ⟨w, hw, fun x => h x w⟩
  obtain ⟨c, hc, hnil, hfc⟩ := exists_casimir (K := K) h
  obtain ⟨m, hm, hm1⟩ := (c.eventually_isCompl_ker_pow_range_pow.and (Filter.eventually_ge_atTop 1)).exists
  let N : LieSubmodule K L W := ⟨LinearMap.ker (c ^ m), fun {x w} hw => by
    have := congr($(((hc x).pow_right m).eq) w)
    simp only [End.mul_apply, toEnd_apply_apply] at this
    change (c ^ m) ⁅x, w⁆ = 0
    rw [← this, show (c ^ m) w = 0 from hw, lie_zero]⟩
  have hN : LinearMap.ker (c ^ m) ≠ ⊤ := fun e => hnil ⟨m, LinearMap.ker_eq_top.1 e⟩
  obtain ⟨w, hw, hw'⟩ := ih _ (hn ▸ Submodule.finrank_lt hN) (W := N) (f ∘ₗ N.toSubmodule.subtype)
    (fun x w => hf x w) (fun e => h0 (LinearMap.ext fun w => by
      obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hm.sup_eq_top.ge (Submodule.mem_top (x := w)))
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      have : f a = 0 := congr($e ⟨a, ha⟩)
      simp [this, pow_succ', hfc f hf])) rfl
  exact ⟨w, hw, fun x => congr(($(hw' x) : W))⟩

end Module

end Science.PhysicalSymmetry.Malcev
