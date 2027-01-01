import GaussianModel.FormsAsCovers.Boundary.LowerBound.PartitionsOfUnity
import GaussianModel.FormsAsCovers.ShtukaGraph.Bands.EvenFourierTransform
import Mathlib.Analysis.Fourier.Convolution

noncomputable section
namespace FormsAsCovers.Boundary.Lower
open Grand Grand.𝔸 MeasureTheory Function Real
open scoped ContDiff FourierTransform ComplexOrder Convolution RealInnerProductSpace
variable {n : ℕ} {f ρ S : ℝ → ℝ} {x w R : ℝ}

structure IsEvenBump (R : ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  even (x : ℝ) : f (-x) = f x
  nonneg (x : ℝ) : 0 ≤ f x
  pos : 0 < f 0
  lt {x : ℝ} : f x ≠ 0 → |x| < R

def Definite (f : ℝ → ℝ) : Prop := ∀ ξ : ℝ, 0 ≤ 𝓕 (fun x => (f x : ℂ)) ξ

def square (ρ : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, ρ y * ρ (x - y)

theorem Definite.mul (h : Definite f) (p : 0 ≤ w) : Definite fun x => w * f x := fun ξ => by
  have := mul_nonneg (Complex.zero_le_real.2 p) (h ξ)
  simpa only [fourier_eq, ← integral_const_mul, Complex.ofReal_mul, mul_smul_comm] using this

namespace IsEvenBump
variable (h : IsEvenBump R ρ)
include h

theorem continuous : Continuous ρ := h.smooth.continuous

theorem compact : HasCompactSupport ρ := .intro (isCompact_Icc (a := -R) (b := R)) fun _ m => by_contra fun z => m (abs_le.1 (h.lt z).le)

theorem mul (p : 0 < w) : IsEvenBump R fun x => w * ρ x :=
  ⟨contDiff_const.mul h.1, by simp [h.even], fun x => mul_nonneg p.le (h.nonneg x), mul_pos p h.pos, fun z => h.lt (right_ne_zero_of_mul z)⟩

protected theorem square : IsEvenBump (2 * R) (square ρ) where
  smooth := h.compact.contDiff_convolution_right (.mul ℝ ℝ) h.continuous.locallyIntegrable h.1
  even x := by rw [square, ← integral_neg_eq_self]; simp only [← neg_sub', h.even, square]
  nonneg x := integral_nonneg fun y => mul_nonneg (h.nonneg _) (h.nonneg _)
  pos := by
    simpa [square, h.even] using (h.continuous.mul h.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) h.compact.mul_right
      (fun _ => mul_self_nonneg _) (mul_pos h.pos h.pos).ne'
  lt {x} z := by
    obtain ⟨y, z⟩ := exists_ne_zero_of_integral_ne_zero z
    have := h.lt (left_ne_zero_of_mul z); have := h.lt (right_ne_zero_of_mul z); grind

end IsEvenBump

open Classical in
def lift (f : ℝ → ℝ) (x : 𝔸) : ℝ := if x.2 ∈ Zhat then f x.1 else 0

theorem lift_ne_zero {x : 𝔸} : lift f x ≠ 0 ↔ x.2 ∈ Zhat ∧ f x.1 ≠ 0 := by simp [lift]

theorem level_lift (c : Continuous f) : Level (lift f) where
  continuous := by
    classical
    have : IsClopen {x : 𝔸 | x.2 ∈ Zhat} := IsClopen.preimage ⟨isCompact_Zhat.isClosed, isOpen_Zhat⟩ continuous_snd
    exact Continuous.if (by simp [this.frontier_eq]) (by fun_prop) continuous_const
  int h := by simp [lift, h]
  congr {x y} h := by
    classical exact if_congr (by simpa using add_mem_cancel_left (y := y.2) (int_of_null h)) (congrArg f (sub_eq_zero.1 (mem_null.1 h).1)) rfl

theorem IsEvenBump.nice (h : IsEvenBump R f) : Nice (lift f) :=
  ⟨level_lift h.continuous, R, fun _ l => by_contra fun z => (h.lt (lift_ne_zero.1 z).2).not_ge l⟩

def chi (x : ℝ) : ℝ := smoothTransition (1 + x) - smoothTransition x

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]

open smoothTransition in
theorem isEvenBump_chi : IsEvenBump 1 chi where
  smooth := by unfold chi; fun_prop
  even x := by
    have e (x) : smoothTransition (1 - x) = 1 - smoothTransition x := by
      have := (pos_denom x).ne'
      simp only [smoothTransition, sub_sub_cancel]; rw [add_comm]; field_simp; ring
    have := e x; have := e (1 + x); grind [chi]
  nonneg x := sub_nonneg.2 (smoothTransition.monotone (by simp))
  pos := by simp
  lt {x} z := by
    have := @zero_of_nonpos x; have := @zero_of_nonpos (1 + x); have := @one_of_one_le x; have := @one_of_one_le (1 + x); grind [chi]

def wide (x : ℝ) : ℝ := (∫ y, chi y)⁻¹ * square chi x

def narrow (w x : ℝ) : ℝ := (square (fun y => chi (y / (w / 2))) 0)⁻¹ * square (fun y => chi (y / (w / 2))) x

section
variable (p : 0 < w)
include p

theorem isEvenBump_half_chi_div : IsEvenBump (w / 2) fun y => chi (y / (w / 2)) :=
  ⟨isEvenBump_chi.1.comp (by fun_prop), by simp [neg_div, isEvenBump_chi.even], fun _ => isEvenBump_chi.nonneg _, by simp, fun z => by
    simpa only [abs_div _ (w / 2), abs_of_pos (half_pos p), div_lt_one (half_pos p)] using isEvenBump_chi.lt z⟩

theorem isEvenBump_narrow : IsEvenBump w (narrow w) := by
  have := (isEvenBump_half_chi_div p).square
  rw [show 2 * (w / 2) = w by ring] at this
  exact this.mul (inv_pos.2 this.pos)

theorem narrow_zero : narrow w 0 = 1 := inv_mul_cancel₀ (isEvenBump_half_chi_div p).square.pos.ne'

end

variable {F : Fin n → ℝ → ℝ}

def AreEvenBumps (F : Fin n → ℝ → ℝ) : Prop := ∀ i, ∃ R, IsEvenBump R (F i)

theorem AreEvenBumps.exists (h : AreEvenBumps F) : ∃ φ : SchwartzMap (Euc (Fin n)) ℝ, ∀ u, φ u = ∏ i, F i (u i) := by
  choose R h using h
  have : HasCompactSupport fun u : Fin n → ℝ => ∏ i, F i (u i) := .intro (isCompact_univ_pi fun i => (h i).compact) fun x m => by
    obtain ⟨i, m⟩ := not_forall.1 (mt Set.mem_univ_pi.2 m)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport (f := F i) m)
  exact ⟨(this.comp_homeomorph (EuclideanSpace.equiv _ ℝ).toHomeomorph).toSchwartzMap
    (contDiff_prod fun i _ => (h i).1.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff), fun _ => rfl⟩

def product (F : Fin n → ℝ → ℝ) : Test (Fin n) ℝ := .cell (Classical.epsilon fun φ : SchwartzMap (Euc (Fin n)) ℝ => ∀ u, φ u = ∏ i, F i (u i)) 0 1

@[simp] theorem level_product : (product F).level = 1 := Test.level_cell_one _

namespace AreEvenBumps
variable (h : AreEvenBumps F)
include h

theorem apply (x) : product F x = ∏ i, lift (F i) (x i) := by
  classical
  simp only [product, Test.cell_apply _ _ one_ne_zero, Classical.epsilon_spec h.exists, lift, Fintype.prod_ite_zero, sub_zero, mem_lattice_one]
  congr

end AreEvenBumps

def halfVec (j : Fin n) : Fin n → 𝔸 := Pi.single j (algebraMap ℚ 𝔸 2⁻¹)

theorem psi_halfVec (j : Fin n) (x) : psi (halfVec j ⬝ᵥ x) = char (x j) := by rw [halfVec, single_dotProduct, ← Algebra.smul_def, char]

def realModulation (j : Fin n) (φ : Test (Fin n) ℝ) : Test (Fin n) ℝ := Test.map Complex.reCLM (Test.modulate (halfVec j) (Test.toComplex φ))

variable {j : Fin n} {φ : Test (Fin n) ℝ}

@[simp] theorem realModulation_apply (x) : realModulation j φ x = (char (x j)).re * φ x := by simp [realModulation, psi_halfVec]

theorem integral_realModulation (h : φ.level = 1) : ∫ x, realModulation j φ x = 0 := by
  simp only [realModulation_apply, ← psi_halfVec, ← Test.mirror_eq]
  by_contra z
  have := (Test.hasLevel_iff.2 ⟨one_ne_zero, h ▸ φ.level_mirror_dvd⟩).support z
  obtain ⟨m, e⟩ := algebraMap_mem_Zhat (q := 2⁻¹).1 (by simpa [halfVec, -map_inv₀] using mem_lattice.1 this j)
  simpa using congrArg Rat.den e

end FormsAsCovers.Boundary.Lower
