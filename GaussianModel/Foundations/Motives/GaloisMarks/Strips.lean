import GaussianModel.Foundations.Motives.GaloisMarks.Defs
import GaussianModel.Foundations.Motives.Averages.Marks
import GaussianModel.Foundations.CurveSquare.Profile

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window log_prime_pos prime_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G]

section
variable {Z : Flow} {φ ψ : Z → ℝ} {U : Set Z} {h a b : ℝ}

theorem mem_of_constIndicatorProfile_pos {z} (p : 0 < constIndicatorProfile h U z) : z ∈ U := mem_of_indicator_ne_zero p.ne'
theorem slab_apply_of_mem {z} (p : z ∈ U) : constIndicatorProfile h U z = h := indicator_of_mem p _
theorem constIndicatorProfile_le (p : 0 ≤ h) (z) : constIndicatorProfile h U z ≤ h := indicator_le_self' (fun _ _ => p) z

theorem isOpenProfile_constIndicatorProfile_Ioo (p : 0 ≤ h) (o : IsOpen U) (l : U ⊆ Z.pos ⁻¹' Ioo a b) : IsOpenProfile (constIndicatorProfile h U) :=
  ⟨indicator_nonneg fun _ _ => p, o.lowerSemicontinuous_indicator p, ⟨h, forall_mem_range.2 (constIndicatorProfile_le p)⟩,
    .intro (Z.isCompact_setOf_pos_mem_Icc a b) fun _ n => indicator_of_notMem (fun m => n (Ioo_subset_Icc_self (l m))) _⟩

theorem mass_constIndicatorProfile (o : IsOpen U) : mass (constIndicatorProfile h U) = volume.real U * h := integral_indicator_const _ o.measurableSet

theorem K_anti (C : Curve D Z) {w : ℕ} (o : IsOpenProfile φ) (o' : IsOpenProfile ψ) (l : φ ≤ ψ) (m : mass ψ < w) : C.K w ψ ≤ C.K w φ := by
  rw [← sup_eq_right.2 l] at m ⊢; exact (C.K_sup o o' m).trans_le inf_le_left

end

variable (D G) in
structure Strips where
  Z : Flow
  C : Curve D Z
  col : Z →* G
  locallyConstant : IsLocallyConstant col
  surjective : Function.Surjective col
  equiv : Z.ker ≃ G
  col_eq (z) : col z = equiv ⟨Z.phase z, Z.pos_phase z⟩
  F : PrimePlace L → G
  marks : IsMarks D F
  col_frob {p} : p ∈ C.good → ∀ᵐ v ∂placesOver D p, col (C.frob (p, v)) = F (p, v)
  t : ℝ
  Γ : ℝ
  Γ_nonneg : 0 ≤ Γ
  energy_le (ξ g) {ℓ h : ℝ} : ℓ ∈ Ioc 0 (1 / 2) → 0 < h →
    let ψ := constIndicatorProfile h {z | Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ col z = g}
    C.energy ψ ≤ .ofReal (Γ * h / ℓ * comass ψ)

structure Fits (w : ℕ) (ℓ h : ℝ) : Prop where
  pos : 0 < ℓ
  le : ℓ ≤ 1 / 2
  thick : 0 < h
  thin : h ≤ w

theorem Fits.width {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : (0 : ℝ) < w := f.thick.trans_le f.thin
theorem Fits.lt {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : h * ℓ < w := by nlinarith [f.le, f.thick, f.thin]

variable (G) in
def co (w : ℕ) (ℓ h : ℝ) : ℝ := h * ℓ / Fintype.card G / w

theorem Fits.co_pos {w : ℕ} {ℓ h : ℝ} (f : Fits w ℓ h) : 0 < co G w ℓ h := by have := f.width; obtain ⟨⟩ := f; unfold co; positivity

namespace Strips
variable (A : Strips D G) {w : ℕ} {ξ ξ' ℓ ℓ' h h' : ℝ} {g : G}

def strip (ξ ℓ h : ℝ) (g : G) : A.Z → ℝ := constIndicatorProfile h {z | A.Z.pos z ∈ Ioo (ξ - A.t) (ξ - A.t + ℓ) ∧ A.col z = g}

def K (w : ℕ) (ξ ℓ h : ℝ) (g : G) : L.Sub Unit := A.C.K w (A.strip ξ ℓ h g)

omit [Fintype G] in
@[simp] theorem col_real (x) : A.col (A.Z.real x) = 1 := by
  simpa using (A.locallyConstant.comp_continuous A.Z.continuous_real).apply_eq_of_preconnectedSpace x 0

omit [Fintype G] in
theorem isOpen (a b g) : IsOpen {z | A.Z.pos z ∈ Ioo a b ∧ A.col z = g} := (isOpen_Ioo.preimage A.Z.continuous_pos).inter (A.locallyConstant {g})

theorem volume_eq (ξ g) (p : 0 ≤ ℓ) : volume.real {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = ℓ / Fintype.card G := by
  have e (g) : volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = volume {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = 1} := by
    obtain ⟨u, rfl⟩ := A.surjective g
    rw [← measure_preimage_mul volume (A.Z.real (-A.Z.pos u) * u)]; simp
  have := measure_iUnion (μ := volume) (f := fun g => {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g})
    (fun a b n => disjoint_left.2 fun z h k => n (h.2 ▸ k.2)) fun g => (A.isOpen ..).measurableSet
  rw [show ⋃ g, {z | A.Z.pos z ∈ Ioo ξ (ξ + ℓ) ∧ A.col z = g} = A.Z.pos ⁻¹' Ioo ξ (ξ + ℓ) by ext; simp,
    A.Z.volume_preimage_pos measurableSet_Ioo] at this
  simp only [Measure.real, e] at this ⊢
  rw [eq_div_iff (by simp)]; simpa [p, mul_comm] using congr($(this).toReal).symm

omit [Fintype G] in
theorem isOpenProfile (ξ ℓ g) (p : 0 ≤ h) : IsOpenProfile (A.strip ξ ℓ h g) := isOpenProfile_constIndicatorProfile_Ioo p (A.isOpen ..) fun _ h => h.1

theorem mass_eq (ξ h g) (p : 0 ≤ ℓ) : mass (A.strip ξ ℓ h g) = h * ℓ / Fintype.card G := by
  rw [strip, mass_constIndicatorProfile (A.isOpen ..), A.volume_eq _ _ p]; ring

theorem sum_mass (ξ h) (p : 0 ≤ ℓ) : ∑ g, mass (A.strip ξ ℓ h g) = h * ℓ := by simp [A.mass_eq _ _ _ p]; field_simp

theorem mass_lt (ξ g) (f : Fits w ℓ h) : mass (A.strip ξ ℓ h g) < w :=
  A.mass_eq ξ h g f.pos.le ▸ (div_le_self (mul_pos f.thick f.pos).le (by simp [Nat.one_le_iff_ne_zero])).trans_lt f.lt

omit [Fintype G] in
theorem energy_ne_top (ξ g) (f : Fits w ℓ h) : A.C.energy (A.strip ξ ℓ h g) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (A.energy_le _ g ⟨f.pos, f.le⟩ f.thick)

theorem rk_K (ξ g) (f : Fits w ℓ h) : rk (A.K w ξ ℓ h g) = 1 - co G w ℓ h := by
  rw [K, A.C.rk_K (A.isOpenProfile _ _ _ f.thick.le) (A.mass_lt _ _ f), A.mass_eq _ _ _ f.pos.le, co]

omit [Fintype G] in
theorem on_K (w ξ ℓ h g) : On A.C.sites (A.K w ξ ℓ h g) := A.C.on_K ..

theorem K_le (ξ g) (f : Fits w ℓ h) (p : 0 ≤ h') (l : h' ≤ h) (a : ξ ≤ ξ') (b : ξ' + ℓ' ≤ ξ + ℓ) : A.K w ξ ℓ h g ≤ A.K w ξ' ℓ' h' g := by
  have o := A.isOpenProfile ξ ℓ g f.thick.le
  refine K_anti _ (A.isOpenProfile _ _ _ p) o (indicator_le' (fun z hz => ?_) fun z _ => o.nonneg z) (A.mass_lt _ _ f)
  exact l.trans (slab_apply_of_mem (by exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩)).ge

def Crosses (ω : PrimePlace L) : Prop := ∀ ⦃w ξ ℓ h ξ' ℓ' h' d⦄ (g), Fits w ℓ h → 0 ≤ h' → 0 < d → h' + d ≤ h → ξ + log ω.1 ≤ ξ' →
  ξ' + ℓ' ≤ ξ + log ω.1 + ℓ → ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ ℓ h g) (A.K w ξ' ℓ' h' (g * A.F ω))

end Strips
end GaussianFoundations.Motives.Marks
