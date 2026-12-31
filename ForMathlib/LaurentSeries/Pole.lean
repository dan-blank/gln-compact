import ForMathlib.LaurentSeries.Basic

open Finset
open scoped LaurentSeries

noncomputable section

namespace LaurentSeries

variable {R R' : Type*} [CommRing R] [CommRing R']

def PoleOrderLE (j : ℤ) (y : R⸨X⸩) : Prop := ∀ m < -j, y.coeff m = 0

theorem exists_poleOrderLE (y : R⸨X⸩) : ∃ d : ℕ, PoleOrderLE d y :=
  ⟨(-y.order).toNat, fun _ hm ↦ HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

theorem PoleOrderLE.neg_le_of_coeff_ne_zero {j m : ℤ} {y : R⸨X⸩} (hy : PoleOrderLE j y)
    (hm : y.coeff m ≠ 0) : -j ≤ m :=
  not_lt.1 fun h ↦ hm (hy m h)

theorem poleOrderLE_coe (g : PowerSeries R) : PoleOrderLE 0 (g : R⸨X⸩) :=
  fun _ hm ↦ by rw [PowerSeries.coeff_coe, if_pos (by omega)]

theorem PoleOrderLE.zero (j : ℤ) : PoleOrderLE j (0 : R⸨X⸩) := fun _ _ ↦ rfl

theorem PoleOrderLE.mono {i j : ℤ} {y : R⸨X⸩} (hy : PoleOrderLE i y) (hij : i ≤ j) :
    PoleOrderLE j y :=
  fun m hm ↦ hy m (by omega)

section LeadingTerm

variable {φ ψ : R⸨X⸩} {A : ℤ}

structure StartsWith (φ : R⸨X⸩) (n : ℤ) (c : R) : Prop where
  eq_zero : ∀ m < n, φ.coeff m = 0
  coeff_eq : φ.coeff n = c

theorem PoleOrderLE.startsWith (hφ : PoleOrderLE A φ) :
    StartsWith φ (-A) (φ.coeff (-A)) := ⟨hφ, rfl⟩

theorem startsWith_order (φ : R⸨X⸩) : StartsWith φ φ.order (φ.coeff φ.order) :=
  ⟨fun _ => HahnSeries.coeff_eq_zero_of_lt_order, rfl⟩

theorem startsWith_single (n : ℤ) (c : R) : StartsWith (HahnSeries.single n c) n c :=
  ⟨fun _ hm => HahnSeries.coeff_single_of_ne hm.ne, HahnSeries.coeff_single_same n c⟩

theorem startsWith_ofPowerSeries (P : PowerSeries R) :
    StartsWith (HahnSeries.ofPowerSeries ℤ R P) 0 (P.coeff 0) :=
  ⟨poleOrderLE_coe P, coeff_coe_powerSeries P 0⟩

namespace StartsWith

variable {n k : ℤ} {c d : R}

theorem poleOrderLE (hφ : StartsWith φ n c) (le : -A ≤ n := by omega) : PoleOrderLE A φ :=
  fun m hm => hφ.eq_zero m (hm.trans_le le)

theorem mul (hφ : StartsWith φ n c) (hψ : StartsWith ψ k d) :
    StartsWith (φ * ψ) (n + k) (c * d) := by
  have coeff_mul := coeff_mul_eq_sum_Icc hφ.eq_zero hψ.eq_zero
  exact ⟨fun m hm ↦ by rw [coeff_mul, Icc_eq_empty_of_lt (by omega), sum_empty],
    by simp [coeff_mul, hφ.coeff_eq, hψ.coeff_eq]⟩

theorem add (hφ : StartsWith φ n c) (hψ : StartsWith ψ n d) : StartsWith (φ + ψ) n (c + d) :=
  ⟨fun m hm => by simp [hφ.eq_zero m hm, hψ.eq_zero m hm], by simp [hφ.coeff_eq, hψ.coeff_eq]⟩

theorem smul (hφ : StartsWith φ n c) (d : R) : StartsWith (d • φ) n (d * c) :=
  ⟨fun m hm => by simp [hφ.eq_zero m hm], by simp [hφ.coeff_eq]⟩

theorem poleOrderLE_sub_iff (hψ : StartsWith ψ (-A) c) :
    PoleOrderLE (A - 1) (φ - ψ) ↔ StartsWith φ (-A) c := by
  refine ⟨fun near ↦ ?_, fun hφ m hm ↦ ?_⟩
  · have difference : StartsWith (φ - ψ) (-A) 0 := ⟨fun m hm ↦ near m (by omega), near _ (by omega)⟩
    simpa using difference.add hψ
  · obtain rfl | lt : m = -A ∨ m < -A := by omega
    · simp [hφ.coeff_eq, hψ.coeff_eq]
    · simp [hφ.eq_zero m lt, hψ.eq_zero m lt]

theorem poleOrderLE_sub (hφ : StartsWith φ (-A) c) (hψ : StartsWith ψ (-A) c) :
    PoleOrderLE (A - 1) (φ - ψ) :=
  hψ.poleOrderLE_sub_iff.2 hφ

theorem map (hφ : StartsWith φ n c) (e : R →+* R') : StartsWith (mapRingHom e φ) n (e c) :=
  ⟨fun m hm ↦ by simp [hφ.eq_zero m hm], by simp [hφ.coeff_eq]⟩

theorem prod {ι : Type*} {s : Finset ι} {φ : ι → R⸨X⸩} {n : ι → ℤ} {c : ι → R}
    (hφ : ∀ i ∈ s, StartsWith (φ i) (n i) (c i)) :
    StartsWith (∏ i ∈ s, φ i) (∑ i ∈ s, n i) (∏ i ∈ s, c i) := by
  induction s using Finset.cons_induction with
  | empty => exact startsWith_single 0 1
  | cons i s hi ih =>
    obtain ⟨first, rest⟩ := (Finset.forall_mem_cons hi _).1 hφ
    simpa only [Finset.prod_cons, Finset.sum_cons] using first.mul (ih rest)

theorem pow (hφ : StartsWith φ n c) (e : ℕ) : StartsWith (φ ^ e) (e * n) (c ^ e) := by
  simpa using prod (s := .range e) fun _ _ => hφ

theorem ne_zero (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (hφ.coeff_eq.trans_ne hc)

theorem order_eq (hφ : StartsWith φ n c) (hc : c ≠ 0) : φ.order = n :=
  order_eq_of_coeff hφ.eq_zero (hφ.coeff_eq.trans_ne hc)

variable {K : Type*} [Field K] {φ : K⸨X⸩} {c : K}

theorem inv (hφ : StartsWith φ n c) (hc : c ≠ 0) : StartsWith φ⁻¹ (-n) c⁻¹ := by
  have ne := hφ.ne_zero hc
  have order_inv : φ⁻¹.order = -n := by
    simpa [ne, hφ.order_eq hc, eq_neg_iff_add_eq_zero, eq_comm] using
      HahnSeries.order_mul (inv_ne_zero ne) ne
  have start := order_inv ▸ startsWith_order φ⁻¹
  refine ⟨start.eq_zero, eq_inv_of_mul_eq_one_right ?_⟩
  simpa [ne] using (hφ.mul start).coeff_eq.symm

theorem zpow (hφ : StartsWith φ n 1) (k : ℤ) : StartsWith (φ ^ k) (k * n) 1 := by
  obtain ⟨e, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using hφ.pow e
  · simpa using (hφ.pow e).inv (by simp)

end StartsWith

end LeadingTerm

namespace PoleOrderLE

variable {i j : ℤ} {y z : R⸨X⸩}

theorem add (hy : PoleOrderLE j y) (hz : PoleOrderLE j z) : PoleOrderLE j (y + z) :=
  (hy.startsWith.add hz.startsWith).poleOrderLE

theorem sub (hy : PoleOrderLE j y) (hz : PoleOrderLE j z) : PoleOrderLE j (y - z) :=
  fun m hm ↦ by simp [hy m hm, hz m hm]

theorem map (hy : PoleOrderLE j y) (e : R →+* R') : PoleOrderLE j (mapRingHom e y) :=
  (hy.startsWith.map e).poleOrderLE

theorem mul (hy : PoleOrderLE i y) (hz : PoleOrderLE j z) : PoleOrderLE (i + j) (y * z) :=
  (hy.startsWith.mul hz.startsWith).poleOrderLE

theorem pow (hy : PoleOrderLE j y) (m : ℕ) : PoleOrderLE (j * m) (y ^ m) :=
  (hy.startsWith.pow m).poleOrderLE (by simp [mul_comm])

end PoleOrderLE

abbrev IsMonicPole (j : ℕ) (y : R⸨X⸩) : Prop := StartsWith y (-j) 1

theorem IsMonicPole.map {j : ℕ} {y : R⸨X⸩} (hy : IsMonicPole j y) (e : R →+* R') :
    IsMonicPole j (mapRingHom e y) := by
  simpa using StartsWith.map hy e

theorem IsMonicPole.mul {i j : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole i y) (hz : IsMonicPole j z) :
    IsMonicPole (i + j) (y * z) := by
  simpa [IsMonicPole, add_comm] using StartsWith.mul hy hz

end LaurentSeries
