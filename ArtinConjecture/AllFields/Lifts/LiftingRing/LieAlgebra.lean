import ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Lie
open Gal Matrix
variable {n : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {t : Fin n → R} {I : Ideal R} (f : R →+* R') {y y' : Ot t} (a b c : Ot t)
local notation "Ι" => Fin (n + 1) × Fin (n + 1) ⊕ Fin n

variable (t) in
theorem generic : ∃ (D : Type) (_ : CommRing D) (f : D →+* R) (σ : R →+* D) (s : Fin n → D), f ∘ s = t ∧ (∀ r, f (σ r) = r) ∧ ∀ j x y, s j * x = s j * y → x = y :=
  by
  refine ⟨Polynomial R, inferInstance, Polynomial.evalRingHom 0, Polynomial.C, fun j => Polynomial.X + Polynomial.C (t j), by ext; simp, by simp, fun j x y e => ?_⟩
  rw [← sub_eq_zero, ← (Polynomial.monic_X_add_C (t j)).mul_right_eq_zero_iff, mul_sub, sub_eq_zero]; exact e

def ent (i l : Fin (n + 1)) : Ot t →ₗ[R] R := entryLinearMap R R i l ∘ₗ (Ot.of t).symm.toLinearMap
@[simp] theorem ent_of (i l) (m : Mat n R) : ent i l (Ot.of t m) = m i l := rfl
theorem ent_ext {a b : Ot t} (h : ∀ i l, ent i l a = ent i l b) : a = b := (Ot.of t).symm.injective (ext h)
theorem ent_mul (i l) : ent i l (a * b) = ∑ m, cst t i m l * ent i m a * ent m l b := rfl
def omap : Ot t →+* Ot (f ∘ t) := .mk' ⟨⟨fun a => Ot.of _ (((Ot.of t).symm a).map f), by simp⟩, fun a b => by simp [Ot.symm_mul, map_orderMul]⟩
  fun a b => ent_ext fun i l => f.map_add (ent i l a) (ent i l b)
@[simp] theorem entry_omap (i l) : ent i l (omap f a) = f (ent i l a) := rfl
theorem exists_omap_eq_of_section {f : R →+* R'} {σ : R' →+* R} (e : ∀ r, f (σ r) = r) (a : Ot (f ∘ t)) : ∃ b, omap f b = a ∧ ∀ i l, ent i l b = σ (ent i l a) :=
  ⟨Ot.of t (.of fun i l => σ (ent i l a)), ent_ext fun _ _ => e _, fun _ _ => rfl⟩

def past (j : Fin n) (i : Fin (n + 1)) : R := if j.1 < i.1 then 1 else 0
def trj (j : Fin n) : Ot t →ₗ[R] R := ∑ i, (past j i : R) • ent i i
variable (t) in
def coef (j : Fin n) (i l : Fin (n + 1)) : R := (past j i - past j l) * cst (Function.update t j 1) i l i
def om : Ot t →ₗ[R] Ot t →ₗ[R] Fin n → R := ∑ i, ∑ l, (ent i l).smulRight ((ent l i).smulRight fun j => coef t j i l)
theorem centralCocycle_apply (j) : om a b j = ∑ i, ∑ l, ent i l a * (ent l i b * coef t j i l) := by simp [om]
theorem cst_loop (t : Fin n → R) (i l) : cst t i l i = wt t i l * wt t l i := by simp [wt_mul]

theorem t_coef (j i l) : t j * coef t j i l = past j i * cst t i l i - past j l * cst t l i l := by
  simp only [coef, past, cst_loop]
  split_ifs with a b b
  · ring
  · have := wt_update t ⟨not_lt.1 b, a⟩
    simp only [wt_of_le _ (show l ≤ i by omega)]; first | linear_combination this | linear_combination -this
  · have := wt_update t ⟨not_lt.1 a, b⟩
    simp only [wt_of_le _ (show i ≤ l by omega)]; first | linear_combination this | linear_combination -this
  · ring

theorem mul_centralCocycle_eq_trace_commutator (j) : t j * om a b j = trj j (a * b) - trj j (b * a) := by
  simp only [centralCocycle_apply, trj, LinearMap.sum_apply, LinearMap.smul_apply, ent_mul, smul_eq_mul, Finset.mul_sum]
  conv_rhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by linear_combination ent i l a * ent l i b * t_coef (t := t) j i l

theorem centralCocycle_omap (j) : om (omap f a) (omap f b) j = f (om a b j) := by simp [centralCocycle_apply, coef, past, map_cst, Function.comp_update]

theorem centralCocycle_pow_pow (i l : ℕ) : om (a ^ i) (a ^ l) = 0 := by
  obtain ⟨D, _, f, σ, s, rfl, e, r⟩ := generic t
  obtain ⟨a, rfl, -⟩ := exists_omap_eq_of_section e a
  ext j
  rw [← (omap f).map_pow, ← (omap f).map_pow, centralCocycle_omap, r j (om _ _ j) 0 (by rw [mul_centralCocycle_eq_trace_commutator, pow_mul_comm]; simp)]; exact f.map_zero

@[simp] theorem centralCocycle_one_right : om a 1 = 0 := by simpa using centralCocycle_pow_pow a 1 0
@[simp] theorem centralCocycle_one_left : om 1 a = 0 := by simpa using centralCocycle_pow_pow a 0 1

def el (u : Fin n → R) : El n R := ⟨(Ot.of t).symm a, u⟩
variable (I) in
def Small : Prop := ∀ i l, ent i l a ∈ I
theorem Small.mul (h : Small I y) (a) : Small I (y * a) := fun _ _ => by rw [ent_mul]; exact sum_mem fun _ _ => I.mul_mem_right _ (I.mul_mem_left _ (h _ _))
def lieCoordinateEquiv : (Ot t × (Fin n → R)) ≃ₗ[R] Ι → R where
  toFun x := Sum.elim (fun c => ent c.1 c.2 x.1) x.2
  invFun m := (Ot.of t (.of fun i l => m (.inl (i, l))), fun j => m (.inr j))
  map_add' _ _ := by ext (_ | _) <;> simp
  map_smul' _ _ := by ext (_ | _) <;> simp
  left_inv _ := rfl
  right_inv _ := by ext (_ | _) <;> rfl
@[simp] theorem crd_apply_inl (x : Ot t × _) (c) : lieCoordinateEquiv x (.inl c) = ent c.1 c.2 x.1 := rfl
@[simp] theorem crd_apply_inr (x : Ot t × _) (j) : lieCoordinateEquiv x (.inr j) = x.2 j := rfl
def br : Ot t →ₗ[R] Ot t →ₗ[R] Ι → R :=
  (((LinearMap.mul R (Ot t) - (LinearMap.mul R (Ot t)).flip).compr₂ (.inl R _ (Fin n → R))) + om.compr₂ (.inr R (Ot t) _)).compr₂ lieCoordinateEquiv.toLinearMap
def adj (y : Ot t) : Matrix Ι Ι R := 1 + (br y ∘ₗ .mulRight R (Ring.inverse y) ∘ₗ .fst R _ _ ∘ₗ lieCoordinateEquiv.symm.toLinearMap).toMatrix'
variable (t) in
def unit (i l : Fin (n + 1)) : Ot t := Ot.of t (single i l 1)
end ArtinAllFields.GaloisLifts.LiftingRing.Lie
