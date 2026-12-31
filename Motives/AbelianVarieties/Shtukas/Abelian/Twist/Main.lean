import Motives.AbelianVarieties.Shtukas.Abelian.Twist.ExactTwist
import Motives.AbelianVarieties.Shtukas.Abelian.Twist.Motive
import Motives.AbelianVarieties.Shtukas.Abelian.Defs
import Motives.AbelianVarieties.Weights.Examples.Basic

noncomputable section
namespace ShtukaTheory.Abelian
open Matrix Filter Topology Galois
open scoped Matrix.Norms.Elementwise

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Twist
variable (V : WeightOne ℓ)

open Classical in
def rep (σ : GalQ) : V.E := if h : σ ∈ V.H then ⟨V.ρ ⟨σ, h⟩, Algebra.subset_adjoin ⟨_, rfl⟩⟩ else 1

theorem val_rep {σ : GalQ} (h : σ ∈ V.H) : V.E.val (rep V σ) = V.ρ ⟨σ, h⟩ := by simp [rep, h]

theorem isRep_rep : IsRep V.H (.range V.p₀) fun σ => V.E.val (rep V σ) where
  isOpen := V.isOpen
  one := (val_rep V (one_mem _)).trans V.ρ.map_one
  mul a b := by rw [val_rep V a, val_rep V b, val_rep V (mul_mem a b), ← map_mul]; rfl
  continuous := continuousOn_iff_continuous_domRestrict.2 (V.continuous.congr fun σ => (val_rep V σ.2).symm)
  unramified hv hp m f := (val_rep V m).trans (V.unramified hv (by simpa using hp) f).2
  weil hv hp m f := val_rep V m ▸ V.weil hv (by simpa using hp) f

theorem span_rep (c : V.Connected) (U : Set GalQ) (hU : U ∈ 𝓝 1) : Submodule.span ℚ_[ℓ] (rep V '' U) = ⊤ := by
  by_contra ne
  obtain ⟨l, ne, le⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  obtain ⟨l, rfl⟩ := LinearMap.dualMap_surjective_of_injective (f := V.E.val.toLinearMap) Subtype.val_injective l
  have e (A : Matrix (Fin V.d) (Fin V.d) ℚ_[ℓ]) :
      MvPolynomial.eval (fun i => A i.1 i.2) (∑ x : Fin V.d × Fin V.d, .C (l (single x.1 x.2 1)) * .X x) = l A := by
    simp [apply_eq_sum l A]
  have z (σ) : l (V.ρ σ) = 0 := (e _).symm.trans <| c _ (Subtype.val ⁻¹' interior U)
    (isOpen_interior.preimage continuous_subtype_val) ⟨1, mem_interior_iff_mem_nhds.2 hU⟩
    (fun σ m => by rw [e, ← val_rep V σ.2]; exact le (Submodule.subset_span ⟨σ, interior_subset m, rfl⟩)) σ
  have : V.E.toSubmodule ≤ LinearMap.ker l := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq, Submodule.span_le]
    rintro _ ⟨σ, rfl⟩
    exact z σ
  exact ne (LinearMap.ext fun a => this a.2)

theorem exists_commute_near {ι α : Type} [Fintype ι] [DecidableEq ι] (s : Set α) (T : α → Matrix ι ι ℤ_[ℓ]) {b : ℕ} (pos : 0 < b)
    (mw : ∀ (j : ℕ) (u : Matrix ι ι ℤ_[ℓ]), (∀ σ ∈ s, ∃ w, T σ * u - u * T σ = ℓ ^ j • w) →
      ∃ w, ∀ σ ∈ s, Commute (T σ) (b • u + ℓ ^ j • w)) {u : Matrix ι ι ℚ_[ℓ]} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ σ ∈ s, ‖PadicInt.Coe.ringHom.mapMatrix (T σ) * u - u * PadicInt.Coe.ringHom.mapMatrix (T σ)‖ ≤ ε) :
    ∃ w, (∀ σ ∈ s, Commute (PadicInt.Coe.ringHom.mapMatrix (T σ)) w) ∧ ‖w - u‖ ≤ ε * (ℓ * b) := by
  set f : Matrix ι ι ℤ_[ℓ] →+* Matrix ι ι ℚ_[ℓ] := PadicInt.Coe.ringHom.mapMatrix
  have inj : Function.Injective f := Matrix.map_injective Subtype.val_injective
  have int (A) (le : ‖A‖ ≤ 1) : ∃ Z, f Z = A := ⟨of fun x y => ⟨A x y, (norm_entry_le_entrywise_sup_norm A).trans le⟩, rfl⟩
  have le (Z) : ‖f Z‖ ≤ 1 := (Matrix.norm_le_iff zero_le_one).2 fun x y => (Z x y).2
  clear_value f
  have lt : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt
  obtain ⟨c, c0, hc⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (r := 1 / (‖u‖ + ε)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at hc
  obtain ⟨j, lo, hi⟩ := exists_nat_pow_near_of_lt_one (mul_pos c0 hε) (by nlinarith [norm_nonneg u])
    (by positivity) (inv_lt_one_of_one_lt₀ lt)
  obtain ⟨Z, hZ⟩ := int (c • u) (by rw [norm_smul]; nlinarith)
  obtain ⟨w, hw⟩ := mw j Z fun σ m => by
    obtain ⟨w, e⟩ := int (((ℓ : ℚ_[ℓ]) ^ j)⁻¹ • c • (f (T σ) * u - u * f (T σ))) <| by
      rw [norm_smul, norm_smul, norm_inv, norm_pow, Padic.norm_p, inv_mul_le_one₀ (by positivity)]
      exact le_trans (by gcongr; exact h σ m) hi
    refine ⟨w, inj ?_⟩
    rw [map_nsmul, e, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow, smul_inv_smul₀ (NeZero.ne _)]
    simp [hZ, smul_sub]
  have b0 : (b : ℚ_[ℓ]) ≠ 0 := by simpa using pos.ne'
  refine ⟨(b * c)⁻¹ • f (b • Z + ℓ ^ j • w), fun σ m => ((hw σ m).map f).smul_right _, ?_⟩
  rw [map_add, map_nsmul, map_nsmul, hZ, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, smul_add,
    inv_smul_smul₀ (mul_ne_zero b0 (norm_pos_iff.1 c0)), add_sub_cancel_left, norm_smul, norm_smul, norm_inv, norm_mul,
    Nat.cast_pow, norm_pow, Padic.norm_p, inv_mul_le_iff₀ (by positivity)]
  rw [pow_succ, mul_inv_lt_iff₀ (by positivity)] at lo
  calc _ ≤ ‖c‖ * ε * ℓ * (‖(b : ℚ_[ℓ])‖ * b) := by gcongr; exact (le w).trans (one_le_norm_mul b pos.ne')
    _ = _ := by ring

theorem height_nonneg {ι : Type} [Fintype ι] (x : ι → Qbar) : 0 ≤ height x :=
  add_nonneg zero_le_one <| Finset.sum_nonneg fun i _ => Real.log_nonneg <| by
    unfold NumberField.absMulHeight₁
    split_ifs with h
    · have := IntermediateField.adjoin.finiteDimensional h
      have : NumberField (IntermediateField.adjoin ℚ {x i}) := {}
      exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
    · rfl

variable [Chebotarev]

theorem frequently_frob (p₀ : ℕ) : ∃ᶠ σ : GalQ in 𝓝 1, ∃ p v, IsPrimeOver p v ∧ p₀ ≤ p ∧ IsFrob v p σ := by
  refine frequently_iff.2 fun hU => ?_
  obtain ⟨F, _, le⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  obtain ⟨C, -, k⟩ := exists_frob_coset
  obtain ⟨S, u⟩ := exists_unram F.fixingSubgroup_isOpen
  obtain ⟨σ, ⟨v, w, f⟩, m⟩ := k _ S _ F.fixingSubgroup_isOpen u (le_max_left _ (p₀ : ℝ)) 1
  exact ⟨σ, le (by rwa [inv_one, one_mul] at m), v.p, v.abs, v.isPrimeOver f.1,
    Nat.cast_le.1 (max_le_iff.1 (mem_window.1 w).2.2.1).2, f.toAbs⟩

end Twist

end ShtukaTheory.Abelian
