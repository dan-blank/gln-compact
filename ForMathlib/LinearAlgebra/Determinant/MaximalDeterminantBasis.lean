import ForMathlib.LinearAlgebra.Determinant.Bounds
import ForMathlib.LinearAlgebra.Determinant.Pivoting
import ForMathlib.LinearAlgebra.Rank.Basic
later_mathlib

open Module Set Submodule

variable {K V F Γ ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Module.exists_basis_coe_eq_comp [Fintype κ] [FiniteDimensional K V] {a : ι → V}
    (spans : ⊤ ≤ span K (range a)) (card : Fintype.card κ = finrank K V) :
    ∃ (e : Basis κ K V) (p : κ → ι), ⇑e = a ∘ p :=
  have ⟨p, independent, top⟩ :=
    exists_linearIndependent_comp_of_span_eq (top_unique spans) (by simpa)
  ⟨.mk independent top.ge, p, Basis.coe_mk ..⟩

namespace Module.Basis

theorem exists_forall_mem_of_span_eq_top [Finite ι] (e : Basis ι K V) {s : Set V}
    (spans : span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  have := e.finiteDimensional_of_finite
  have := Fintype.ofFinite ι
  obtain ⟨b, p, hb⟩ : ∃ (b : Basis ι K V) (p : ι → s), ⇑b = (↑) ∘ p :=
    exists_basis_coe_eq_comp (by simp [spans]) (finrank_eq_card_basis e).symm
  exact ⟨b, by simp [hb]⟩

variable [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V)

theorem det_update (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  rw [e.det.eq_smul_basis_det b, AlternatingMap.smul_apply, AlternatingMap.smul_apply, b.det_self,
    b.det_apply, b.toMatrix_update, b.toMatrix_self, ← Matrix.cramer_apply]
  simp

end Ring

variable (e : Basis ι K V)

theorem exists_coe_eq {x : ι → V} (ne : e.det x ≠ 0) : ∃ b : Basis ι K V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 ne.isUnit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩

end Module.Basis

section Largest

variable [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] (v : F) [Fintype κ] [DecidableEq κ] {w : ι → Γ}

variable [Finite ι]

theorem Module.exists_basis_subfamily_weighted_repr_le {a : ι → V} (spans : ⊤ ≤ span K (range a))
    (card : Fintype.card κ = finrank K V) (hw : ∀ i, 0 < w i) :
    ∃ (b : Basis κ K V) (p : κ → ι), ⇑b = a ∘ p ∧ ∀ i j, v (b.repr (a i) j) * w i ≤ w (p j) := by
  have : FiniteDimensional K V := ⟨fg_def.2 ⟨_, finite_range a, top_le_iff.1 spans⟩⟩
  obtain ⟨e, p₀, he⟩ := exists_basis_coe_eq_comp spans card
  have : Nonempty (κ → ι) := ⟨p₀⟩
  obtain ⟨p, largest⟩ := Finite.exists_max fun p : κ → ι ↦ v (e.det (a ∘ p)) * ∏ j, w (p j)
  have pos : 0 < v (e.det (a ∘ p)) * ∏ j, w (p j) :=
    (largest p₀).trans_lt' (by simpa [← he, e.det_self] using Finset.prod_pos fun j _ ↦ hw (p₀ j))
  obtain ⟨b, hb⟩ := e.exists_coe_eq (x := a ∘ p) fun zero ↦ by simp [zero] at pos
  refine ⟨b, p, hb, fun i j ↦ le_of_mul_le_mul_left ?_ pos⟩
  let q := Function.update p j i
  have det_eq : e.det (a ∘ q) = e.det (a ∘ p) * b.repr (a i) j := by
    rw [Function.comp_update, ← hb, e.det_update]
  have weight_eq : (∏ l, w (q l)) * w (p j) = (∏ l, w (p l)) * w i := by
    simp only [q, Function.apply_update fun _ ↦ w, Finset.prod_update_of_mem (Finset.mem_univ j),
      Fintype.prod_eq_mul_prod_compl j fun l ↦ w (p l), Finset.compl_eq_univ_sdiff]
    ac_rfl
  calc (v (e.det (a ∘ p)) * ∏ l, w (p l)) * (v (b.repr (a i) j) * w i)
      = w (p j) * (v (e.det (a ∘ q)) * ∏ l, w (q l)) := by
        rw [mul_comm (w (p j)), mul_assoc _ _ (w (p j)), weight_eq, det_eq, map_mul]
        ac_rfl
    _ ≤ _ := (mul_le_mul_of_nonneg_left (largest q) (hw _).le).trans_eq (mul_comm ..)

theorem Module.exists_linearIndependent_weighted_coeff_le (a : ι → V) (hw : ∀ i, 0 < w i) :
    ∃ (ρ : Fin (finrank K (span K (range a))) → Dual K V) (p : Fin _ → ι),
      LinearIndependent K (a ∘ p) ∧
        ∀ i, (∀ j, v (ρ j (a i)) * w i ≤ w (p j)) ∧ a i = ∑ j, ρ j (a i) • a (p j) := by
  let W := span K (range a)
  let a' (i : ι) : W := ⟨a i, subset_span (mem_range_self i)⟩
  have spans : span K (range a') = ⊤ := (span_range_subtype_eq_top_iff W _).2 rfl
  obtain ⟨b, p, hb, small⟩ :=
    exists_basis_subfamily_weighted_repr_le v spans.ge (Fintype.card_fin _) hw
  choose ρ extension using fun j ↦ (b.coord j).exists_extend
  have coord_eq (i j) : ρ j (a i) = b.repr (a' i) j := congr($(extension j) (a' i))
  have independent : LinearIndependent K (a' ∘ p) := hb ▸ b.linearIndependent
  refine ⟨ρ, p, independent.map' W.subtype W.ker_subtype, fun i ↦ ?_⟩
  simp only [coord_eq]
  exact ⟨small i, by simpa [hb, a'] using congrArg W.subtype (b.sum_repr (a' i)).symm⟩

theorem Module.exists_basis_dual_entries_weighted_le {φ : V →ₗ[K] ι → K} (hφ : Function.Injective φ)
    (card : Fintype.card κ = finrank K V) (hw : ∀ i, 0 < w i) :
    ∃ (b : Basis κ K V) (p : κ → ι), (∀ j i, v (φ (b j) i) * w i ≤ w (p j)) ∧
      ∀ j l, φ (b j) (p l) = if j = l then 1 else 0 := by
  have : FiniteDimensional K V := .of_injective φ hφ
  let ℓ (i : ι) : Dual K V := .proj i ∘ₗ φ
  have spans : span K (range ℓ) = ⊤ := span_eq_top_of_ne_zero fun x ne ↦ by
    simpa [ℓ] using Function.ne_iff.1 ((map_ne_zero_iff φ hφ).2 ne)
  obtain ⟨B, p, hB, small⟩ :=
    exists_basis_subfamily_weighted_repr_le v spans.ge (card.trans Subspace.dual_finrank_eq.symm) hw
  let b := B.dualBasis.map (evalEquiv K V).symm
  have entry (j i) : φ (b j) i = B.repr (ℓ i) j := by
    change ℓ i (b j) = _
    simp [b]
  refine ⟨b, p, fun j i ↦ by simpa only [entry] using small i j, fun j l ↦ ?_⟩
  rw [entry, show ℓ (p l) = B l from congrFun hB.symm l, B.repr_self_apply]
  exact if_congr eq_comm rfl rfl

end Largest

variable {ι' : Type*} [Finite ι] [Finite ι'] [Fintype κ] [DecidableEq κ] (ω : ι → Dual K V)
  {η : ι' → Dual K V} (separates : ∀ x, (∀ i, η i x = 0) → x = 0)
  (card : Fintype.card κ = finrank K V)
include separates card
