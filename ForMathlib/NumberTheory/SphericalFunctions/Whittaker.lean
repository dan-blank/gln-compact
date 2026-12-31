import ForMathlib.NumberTheory.SphericalFunctions.Eigen
import ForMathlib.NumberTheory.SplitGroups.Defs

open Finset Matrix MvPolynomial

noncomputable section

namespace Science.SphericalFunctions

open SplitGroups (HasConductor)

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K] {n : ℕ} {ϖ : Kˣ}

variable {ψ : AddChar K ℂ}

private def mul_superdiagonal_eq_add (u : GL (Fin n) K) : K :=
  ∑ i : Fin n, ∑ j : Fin n with j.val = i.val + 1, u.1 i j

private theorem superdiag_one : mul_superdiagonal_eq_add (1 : GL (Fin n) K) = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => one_apply_ne ?_
  rintro rfl
  simp at hj

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem HasConductor.map_eq_one (hψ : HasConductor R ψ) {x : K} (hx : x ∈ (algebraMap R K).range) :
    ψ x = 1 := by
  simpa using (hψ x).2 hx 1

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem map_superdiag (hψ : HasConductor R ψ) {u : GL (Fin n) K}
    (hu : u ∈ maximalCompact R K n) : ψ (mul_superdiagonal_eq_add u) = 1 :=
  HasConductor.map_eq_one hψ (sum_mem fun i _ => sum_mem fun j _ => ((mem_maximalCompact_iff u).1 hu).1 i j)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem IsWhittaker.right {W : GL (Fin n) K → ℂ} (hW : IsWhittaker R ψ W) :
    ∀ k ∈ maximalCompact R K n, ∀ g, W (g * k) = W g := fun k hk g => by
  have := hW 1 (one_mem _) k hk g
  change _ = ψ (mul_superdiagonal_eq_add 1) * _ at this
  simpa [superdiag_one] using this

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
private theorem IsWhittaker.left {W : GL (Fin n) K → ℂ} (hW : IsWhittaker R ψ W)
    {u : GL (Fin n) K} (hu : u ∈ upperUnipotent K n) (g : GL (Fin n) K) :
    W (u * g) = ψ (mul_superdiagonal_eq_add u) * W g := by
  simpa [mul_superdiagonal_eq_add] using hW u hu 1 (one_mem _) g

private def elementary {i j : Fin n} (h : i ≠ j) (c : K) : GL (Fin n) K :=
  ⟨transvection i j c, transvection i j (-c), by simp [transvection_mul_transvection_same _ _ h],
    by simp [transvection_mul_transvection_same _ _ h]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem IsWhittaker.torus_eq_zero (hϖ : IsUniformizer R ϖ) (hψ : HasConductor R ψ)
    {W : GL (Fin n) K → ℂ} (hW : IsWhittaker R ψ W) {l : Fin n → ℤ} (hl : ¬ Antitone l) :
    W (torus ϖ l) = 0 := by
  obtain ⟨i, j, hij, hlt⟩ := exists_lt_of_not_antitone hl
  have hlt' : i < j := by rw [Fin.lt_def]; omega
  obtain ⟨a, ha⟩ : ∃ a : R, ψ (algebraMap R K a * (ϖ : K) ^ (l i - l j)) ≠ 1 := by
    by_contra! h
    have := (hϖ.zpow_mem_range_iff _).1 ((hψ _).1 h)
    omega
  set u := elementary hlt'.ne (algebraMap R K a) with hu
  have huv (a' b) : u.1 a' b = (if a' = b then 1 else 0) +
      if i = a' ∧ j = b then algebraMap R K a else 0 := by
    simp [hu, elementary, transvection, one_apply, single_apply]
  have huN : u ∈ upperUnipotent K n :=
    ⟨blockTriangular_transvection (b := id) hlt'.le _, fun c => by
      rw [huv, if_pos rfl, if_neg, add_zero]
      rintro ⟨rfl, rfl⟩
      exact hlt'.false⟩
  have huK : u ∈ maximalCompact R K n := by
    rw [mem_maximalCompact_iff_of_mem_upperUnipotent huN]
    intro a' b
    rw [huv]
    refine add_mem ?_ ?_ <;> split_ifs <;> simp [one_mem, zero_mem]
  have h := hW.left (torus_conj_mem (ϖ := ϖ) l huN) (torus ϖ l)
  rw [inv_mul_cancel_right, hW.right u huK] at h
  have hs : mul_superdiagonal_eq_add (torus ϖ l * u * (torus ϖ l)⁻¹) =
      algebraMap R K a * (ϖ : K) ^ (l i - l j) := by
    unfold mul_superdiagonal_eq_add
    rw [sum_eq_single i, sum_eq_single j]
    · simp [torus_conj_apply, huv, hlt'.ne, mul_comm]
    · intro b hb hbj
      exact absurd (Fin.ext (by simp at hb; omega)) hbj
    · simp [hij]
    · intro b _ hb
      refine sum_eq_zero fun c hc => ?_
      have : b ≠ c := by rintro rfl; simp at hc
      simp [torus_conj_apply, huv, this, hb.symm]
    · simp
  rw [hs] at h
  by_contra h0
  exact ha (mul_right_cancel₀ h0 (h.symm.trans (one_mul _).symm))

omit [IsDomain R] [IsDiscreteValuationRing R] in
private theorem IsWhittaker.torus_mul (hϖ : IsUniformizer R ϖ) (hψ : HasConductor R ψ)
    {W : GL (Fin n) K → ℂ} (hW : IsWhittaker R ψ W) {l : Fin n → ℤ} (hl : Antitone l) :
    ∀ u ∈ upperUnipotent K n, u ∈ maximalCompact R K n → ∀ g,
      W (torus ϖ l * u * g) = W (torus ϖ l * g) := fun u hu hk g => by
  have := hW.left (torus_conj_mem (ϖ := ϖ) l hu) (torus ϖ l * g)
  rw [map_superdiag hψ (torus_conj_mem_maximalCompact hϖ hl hu hk), one_mul] at this
  rw [← this]
  congr 1
  group

private theorem symmetrizeLaurent_zero_left {l : Fin n → ℤ} (hl : Antitone l) (α : Fin n → ℂˣ) :
    symmetrizeLaurent 0 l α = schurLaurent l α := by
  rw [symmetrizeLaurent_of_antitone _ hl, schurLaurent]
  simp [stabilizerFactor_zero_left]

variable [Finite (IsLocalRing.ResidueField R)]

theorem casselman_shalika (hϖ : IsUniformizer R ϖ) {ψ : AddChar K ℂ} (hψ : HasConductor R ψ)
    {α : Fin n → ℂˣ} {W : GL (Fin n) K → ℂ} (hW : IsWhittaker R ψ W)
    (he : IsHeckeEigenfunction R ϖ α W) (l : Fin n → ℤ) :
    (Antitone l → W (torus ϖ l) = sqrtCard R ^ (-twoRho l) * schurLaurent l α * W 1) ∧
      (¬ Antitone l → W (torus ϖ l) = 0) := by
  refine ⟨fun hl => ?_, hW.torus_eq_zero hϖ hψ⟩
  have h := torus_value (τ := 0) hϖ le_rfl hW.right (fun l hl => hW.torus_mul hϖ hψ hl)
    (fun m i j hij hm => by
      rw [hW.torus_eq_zero hϖ hψ fun h => by
        have := h (show i ≤ j by rw [Fin.le_def]; omega)
        omega]
      simp) he hl
  simp only [Complex.ofReal_zero, map_zero, qFactorial_zero_left, one_mul, smul_eq_mul,
    symmetrizeLaurent_zero_left hl] at h
  rw [mul_assoc, ← h, _root_.zpow_neg, inv_mul_cancel_left₀ (zpow_ne_zero _ sqrtCard_ne_zero)]

end Science.SphericalFunctions
