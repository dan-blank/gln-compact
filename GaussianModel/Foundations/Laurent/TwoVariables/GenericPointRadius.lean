import GaussianModel.Foundations.Laurent.TwoVariables.Taylor

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function
variable {F : Type} [OpField F] {X : Ser (Ser F)} {x : Ser F} {p q : ℕ} {r a b : ℝ}

def radius (p q : ℕ) : Ser F →ₒ Ser (Ser F) := (subst (t _ ^ q * (1 + C.scalar (t F) * t _ ^ p))).comp (map C)

def zoom (p q : ℕ) : Ser (Ser F) →ₒ Ser (Ser F) := (dilate (t F ^ p)).comp (map (expand q))

def atRadius (p q : ℕ) : PartialHom (Ser (Ser F)) (Ser (Ser F)) := Ser.swap.comp (zoom p q)

def slide (p : ℕ) : Ser (Ser F) →ₒ Ser (Ser (Ser F)) := (dilate ((1 + C.scalar (t F) * t _ ^ p) * (t _ ^ p)⁻¹)).comp (under shift)

theorem radius_unit (hp : p ≠ 0) : 1 + C.scalar (t F) * t _ ^ p ≠ 0 ∧ ord (1 + C.scalar (t F) * t _ ^ p) = 0 := one_add_of_ord (by simp; omega)
theorem ord_radius (hp : p ≠ 0) : ord (t _ ^ q * (1 + C.scalar (t F) * t _ ^ p)) = q := by simp [radius_unit hp]

instance : Adic (radius (F := F) p q) := by unfold radius; infer_instance
instance {N : Null F} : Weak (radius p q) N.ser.ser N.ser := by unfold radius; infer_instance
instance {N : Null F} : Weak (slide p) N.ser.ser.ser N.ser.ser := by unfold slide; infer_instance
@[simp] theorem radius_C (x : F) : radius p q (C x) = C (C x) := by simp [radius]

@[simp] theorem radius_t (hp : p ≠ 0) (hq : q ≠ 0) : (radius p q).scalar (t F) = t _ ^ q * (1 + C.scalar (t F) * t _ ^ p) := by
  rw [radius, comp_scalar_apply, map_t, subst_t (by rw [ord_radius hp]; omega)]

theorem zoom_mem_iff (hq : q ≠ 0) : zoom p q X ∈ Val₂ (q * a) 0 ↔ X ∈ ValAt (p / q) a := by
  simp [← valAt_zero, zoom, rotate_mem_valAt_iff, (scales_expand hq).mem_valAt_iff, hq, -map_pow]

protected theorem ValAt.zoom (h : X ∈ ValAt r a) (hq : q ≠ 0) (l : r ≤ p / q) : zoom p q X ∈ Val₂ (q * a) 0 := (zoom_mem_iff hq).2 (ValAt.mono_radius h l)
protected theorem ValAt.atRadius (h : X ∈ ValAt r a) (hq : q ≠ 0) (l : r ≤ p / q) : atRadius p q X ∈ Val₂ 0 (q * a) := Val₂.swap (ValAt.zoom h hq l)

@[simp] theorem atRadius_C (h : x ∈ series F) : atRadius p q (C x) = expand q (map C x) := by simp [atRadius, zoom, h]

@[simp] theorem atRadius_taylor (hp : p ≠ 0) (hq : q ≠ 0) (h : x ∈ series F) : atRadius p q (taylor x) = radius p q x := by
  have l : (0 : ℝ) ≤ p / q := by positivity
  have e {x} (h : x ∈ series F) : swapped ((zoom p q).comp taylor) x = atRadius p q (taylor x) :=
    swapped_apply (fun _ _ v => Val₂.plane (ValAt.zoom (ValAt.taylor v) hq l)) h
  have := Scales.adic (φ := swapped ((zoom p q).comp taylor)) (r := q) ⟨by positivity, fun v => e (Val.series v) ▸ (ValAt.atRadius (ValAt.taylor v) hq l).1⟩
  rw [← e h]; congr 1
  refine hom_ext (by simp [e]) ?_
  have : zoom p q (taylor (algebraMap _ (Ser F) (t F))) = monomial₂ q 0 1 + monomial₂ (q + p : ℕ) 1 1 := by
    simp only [← OpHom.algebraMap_scalar, monomial₂_eq, map_one, ← Algebra.algebraMap_eq_smul_one, ← map_add, zpow_natCast]; congr 1
    simp [zoom, hq]; ring
  rw [scalar_eq_iff, e (by simp), atRadius, PartialHom.comp_apply, this, map_add, swap_monomial₂, swap_monomial₂, radius_t hp hq]
  simp only [monomial₂_eq, map_one, ← Algebra.algebraMap_eq_smul_one, ← map_add, zpow_natCast]; congr 1
  simp; ring

@[simp] theorem slide_C_C (x : F) : slide p (C (C x)) = C (C (C x)) := by simp [slide, deforms_shift.under_C]
@[simp] theorem slide_t : (slide p).scalar (t (Ser F)) = C.scalar (t _) := by simp [slide, deforms_shift.under_t]
end GaussianFoundations.Laurent.Ser
