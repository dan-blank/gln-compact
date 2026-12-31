import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.ComplexConjugation
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.MinkowskiLevelOne

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.MainTheorems₃ GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms
open AlgEquiv (restrictNormalHom)
namespace Free

theorem eq_one {d k : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (k0 : k ≠ 0) (hk : A ^ k = 1) (h1 : A.det = 1) (h : d ≤ Module.finrank ℂ (LinearMap.ker (A - 1).toLin') + 1) : A = 1 := by
  have rk := (A - 1).toLin'.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at rk
  obtain ⟨x, hx⟩ := finrank_le_one_iff.1 (show Module.finrank ℂ (LinearMap.range (A - 1).toLin') ≤ 1 by omega)
  choose y hy using fun j => hx ⟨_, Pi.single j 1, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ x, A = 1 + vecMulVec x y := ⟨x.1, eq_add_of_sub_eq' (ext fun i j => by simpa [vecMulVec_apply, mul_comm, one_apply, Pi.single_apply] using congr(($(hy j)).1 i).symm)⟩
  rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, add_eq_left] at h1
  have p (n : ℕ) : (1 + vecMulVec z y) ^ n = 1 + (n : ℂ) • vecMulVec z y := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ, ih, mul_add, add_mul, vecMulVec_mul_vecMulVec, h1, add_smul, add_assoc]
  simpa [p, k0] using hk

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {d : ℕ} (r : Gal(E/K) →* GL (Fin d) ℂ) (P : Pl E)
theorem exists_bot : ∃ n, ∀ i ≥ n, lower K P i = ⊥ := by
  have (σ : Gal(E/K)) (h : σ ≠ 1) : ∃ n, σ ∉ lower K P n := by_contra fun n => h (AlgEquiv.ext (RingHom.congr_fun (IsFractionRing.ringHom_ext (A := 𝓞 E) (f1 := σ) (f2 := .id E) fun x => congrArg Subtype.val (show σ • x = x by
    rw [← sub_eq_zero, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isDomain _ P.isPrime.ne_top, Ideal.mem_iInf]
    exact fun i => Ideal.pow_le_pow_right i.le_succ (not_exists_not.1 n i x)))))
  choose! m h using this
  exact ⟨Finset.univ.sup m, fun i l => eq_bot_iff.2 fun σ k => by_contra fun n => h σ n fun x =>
    Ideal.pow_le_pow_right (Nat.succ_le_succ ((Finset.le_sup (Finset.mem_univ σ)).trans l)) (k x)⟩

theorem le_exponent : (d : ℝ) - Module.finrank ℂ (fixed r P 0) ≤ exponent r P := by
  obtain ⟨n, hn⟩ := exists_bot (K := K) P
  rw [exponent, Lower.sums (fun i => Nat.card (lower K P i)) (fun i => Module.finrank ℂ (fixed r P i)) Nat.card_pos.ne' fun i l => Lower.fixed_top r P (hn i l), add_sub_assoc]
  refine le_add_of_nonneg_left (finsum_nonneg fun i => div_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 ?_)) (by positivity))
  exact_mod_cast (fixed r P (i + 1)).finrank_le.trans_eq (Module.finrank_fin_fun ℂ)

theorem mem_of_inertia [IsGalois ℚ E] (H : Subgroup Gal(E/ℚ)) [H.Normal] (h : ∀ Q : Pl E, lower ℚ Q 0 ≤ H) (σ) : σ ∈ H := by
  let L := IntermediateField.fixedField H
  have k : (restrictNormalHom L).ker = H := L.restrictNormalHom_ker.trans (IntermediateField.fixingSubgroup_fixedField H)
  refine k.le (Link.ST.MinkowskiRankTwo.eq_one (L := L) (fun Q _ g m => ?_) _)
  obtain ⟨𝔔, _, _⟩ := Q.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E)
  have : Algebra.IsInvariant (𝓞 L) (𝓞 E) H := ⟨fun b hb => ⟨⟨⟨b, fun g => congrArg Subtype.val (hb g)⟩, (isIntegral_algebraMap_iff (B := E)).1 b.2⟩, rfl⟩⟩
  obtain ⟨τ, a, rfl⟩ := (Ideal.map_inertia_of_surjective (restrictNormalHom L) H Q 𝔔 (AlgEquiv.restrictNormalHom_surjective E) k.ge
    fun σ x => RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes σ L (x : L))).ge (show g ∈ _ from fun x => by simpa using m x)
  exact k.ge (h ⟨𝔔, inferInstance, Ring.ne_bot_of_isMaximal_of_not_isField ‹_› (RingOfIntegers.not_isField E)⟩ (by simpa [lower] using a))
end Free
open Free

end GeneralLinearForms.Least
