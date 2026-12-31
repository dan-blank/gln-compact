import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.HermiteNormalForm

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField
open scoped Matrix

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {v : Place k} {j : ℕ}

open Hermite
open scoped Pointwise

namespace Hermite

theorem isPrimeIdele_unif (v : Place k) : IsPrimeIdele v (unif v) := ⟨unif_fst v, fun _ => unif_of_ne, val_unif v⟩

theorem cong_refl (a : G k n) : a * a⁻¹ ∈ congruence n {v} 0 := by
  rw [mul_inv_cancel]; exact (Cong k n _ _).one_mem

theorem isReps_iff {R : Finset (G k n)} : IsReps v j R ↔ Lists v j R id :=
  ⟨fun h => ⟨h.mem, fun a ha _ hb e => (h.unique a (h.mem a ha)).unique ⟨ha, cong_refl a⟩ ⟨hb, e⟩, fun a ha => (h.unique a ha).exists⟩,
    fun h => ⟨h.mem, fun a ha => let ⟨b, hb, e⟩ := h.surj a ha
      ⟨b, ⟨hb, e⟩, fun c hc => h.inj c hc.1 b hb (cong_trans (cong_symm hc.2) e)⟩⟩⟩

theorem coset_eq {a b : G k n} : a • congruence n {v} 0 = b • congruence n {v} 0 ↔ a⁻¹ * b ∈ congruence n {v} 0 :=
  leftCoset_eq_iff (Cong k n {v} 0)

end Hermite

variable (n v j) in
theorem exists_isReps : ∃ R : Finset (G k n), IsReps v j R ∧
    ∀ F g, heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ a ∈ R, F (g * a⁻¹) := by
  classical
  let X := (· • congruence n {v} 0) '' {a : G k n | a⁻¹ ∈ orderSet n v j}
  have fin : X.Finite := by
    refine (((Finset.piAntidiag (.univ : Finset (Fin n)) j).sigma (box v)).finite_toSet.image
      fun p => (herm (unif v) p.1 p.2)⁻¹ • congruence n {v} 0).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨p, hp, e⟩ := (lists_herm (isPrimeIdele_unif v) n j).surj _ ha
    exact ⟨p, hp, (coset_eq.2 e).symm⟩
  let f (C : Set (G k n)) := Classical.epsilon (· ∈ C)
  have near (a : G k n) : a⁻¹ * f (a • congruence n {v} 0) ∈ congruence n {v} 0 :=
    (mem_leftCoset_iff a).1 (Classical.epsilon_spec (p := (· ∈ a • congruence n {v} 0)) ⟨a * 1, 1, (Cong k n _ _).one_mem, rfl⟩)
  have self : ∀ C ∈ X, f C • congruence n {v} 0 = C := by
    rintro _ ⟨a, -, rfl⟩; exact (coset_eq.2 (near a)).symm
  refine ⟨fin.toFinset.image fun C => (f C)⁻¹, isReps_iff.2 ⟨?_, ?_, fun a ha => ?_⟩, fun F g => ?_⟩
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset]
    rintro _ ⟨a, ha, rfl⟩
    simpa using mul_mem_orderSet (mem_cong.1 ((Cong k n _ _).inv_mem (near a))) ha
  · simp only [Finset.forall_mem_image, Set.Finite.mem_toFinset, id, inv_inv]
    intro C hC C' hC' e
    rw [← coset_eq, self C hC, self C' hC'] at e
    rw [e]
  · exact ⟨_, Finset.mem_image_of_mem _ (fin.mem_toFinset.2 ⟨a⁻¹, by simpa using ha, rfl⟩), by simpa using near a⁻¹⟩
  · rw [Finset.sum_image fun C hC C' hC' e => by
      rw [← self C (by simpa using hC), ← self C' (by simpa using hC'), inv_injective e]]
    simp only [inv_inv]
    rw [← finsum_mem_eq_finite_toFinset_sum _ fin]
    rfl

theorem Hermite.Lists.heckeT_eq {ι : Type} {S : Finset ι} {a : ι → G k n} (h : Lists v j S a) {F : G k n → ℂ}
    (hF : Fixed (congruence n {v} 0) F) (g) :
    heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ i ∈ S, F (g * (a i)⁻¹) := by
  obtain ⟨R, hR, e⟩ := exists_isReps n v j
  rw [e, h.sum_eq (isReps_iff.1 hR) (fun a => F (g * a⁻¹)) fun a b e => by rw [← hF _ e]; group]
  rfl

theorem IsReps.heckeT_eq {R : Finset (G k n)} (h : IsReps v j R) {F : G k n → ℂ} (hF : Fixed (congruence n {v} 0) F) (g) :
    heckeT v j F g = (((√(ResidueFieldSize v) : ℝ) : ℂ) ^ (j * (n - 1)))⁻¹ * ∑ a ∈ R, F (g * a⁻¹) := (isReps_iff.1 h).heckeT_eq hF g

theorem IsReps.card_le {R : Finset (G k n)} (h : IsReps v j R) : R.card ≤ (ResidueFieldSize v ^ j) ^ (2 * n) := by
  have two : 1 < ResidueFieldSize v := NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [Finset.card_eq_sum_ones, (isReps_iff.1 h).sum_eq (lists_herm (isPrimeIdele_unif v) n j) (fun _ => 1) fun _ _ _ => rfl,
    ← Finset.card_eq_sum_ones, Finset.card_sigma, two_mul, pow_add]
  have le : ∀ d ∈ Finset.piAntidiag (.univ : Finset (Fin n)) j, ∀ i, d i ≤ j := fun d hd i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Finset.mem_piAntidiag.1 hd).1.le
  refine (Finset.sum_le_card_nsmul _ _ ((ResidueFieldSize v ^ j) ^ n) fun d hd => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [box, Fintype.card_piFinset]
    refine (Finset.prod_le_prod₀ (g := fun p : Fin n × Fin n => ResidueFieldSize v ^ d p.2) (fun _ _ => Nat.zero_le _) fun p _ => ?_).trans ?_
    · split_ifs
      · exact card_res.le
      · exact Nat.one_le_pow _ _ (by omega)
    · rw [Fintype.prod_prod_type]; simp [Finset.prod_pow_eq_pow_sum, (Finset.mem_piAntidiag.1 hd).1]
  · refine (Finset.card_le_card (t := Fintype.piFinset fun _ => Finset.range (ResidueFieldSize v ^ j)) fun d hd => ?_).trans (by simp)
    simpa using fun i => (le d hd i).trans_lt (Nat.lt_pow_self two)

end AutomorphicGLn.Family
