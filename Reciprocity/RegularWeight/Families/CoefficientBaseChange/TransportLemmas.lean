import Mathlib
import Mathlib.RingTheory.MvPowerSeries.Basic
import Functoriality.SmallRank.Statements.UnitaryShimuraVariety.HasseInvariant
section

noncomputable section
namespace NonPolarizableAndCovers.PlaceEqualityTransport

def trF {ι : Type} (X : ι → Type) [∀ i, Semiring (X i)] {i j : ι} (h : i = j) : X i ≃+* X j := by
  subst h; exact RingEquiv.refl _

theorem transport_heq {ι : Type} (X : ι → Type) [∀ i, Semiring (X i)] {i j : ι} (h : i = j) (y : X i) :
    HEq (trF X h y) y := by
  subst h; rfl

def mEq {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n) :
    Matrix (Fin n) (Fin n) A ≃+* Matrix (Fin n') (Fin n') B := by
  subst h; exact ψ.mapMatrix

theorem mEq_apply {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n)
    (M : Matrix (Fin n) (Fin n) A) (i j : Fin n') : mEq ψ h M i j = ψ (M (Fin.cast h i) (Fin.cast h j)) := by
  subst h; rfl

theorem mEq_det {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n)
    (M : Matrix (Fin n) (Fin n) A) : (mEq ψ h M).det = ψ M.det := by
  subst h; exact (RingHom.map_det ψ.toRingHom M).symm

theorem mEq_diag {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n)
    (d : Fin n → A) : mEq ψ h (Matrix.diagonal d) = Matrix.diagonal fun i => ψ (d (Fin.cast h i)) := by
  ext i j
  rw [mEq_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have : Fin.cast h i ≠ Fin.cast h j := fun e => hij (Fin.cast_injective h e)
    simp [Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ this]

def gEq {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n) :
    GL (Fin n) A ≃* GL (Fin n') B :=
  Units.mapEquiv (mEq ψ h).toMulEquiv

theorem gEq_apply {A B : Type} [CommRing A] [CommRing B] (ψ : A ≃+* B) {n n' : ℕ} (h : n' = n)
    (x : GL (Fin n) A) (i j : Fin n') : (gEq ψ h x).val i j = ψ (x.val (Fin.cast h i) (Fin.cast h j)) :=
  mEq_apply ψ h x.val i j

def valuationSubringEquiv {K K' : Type} [Field K] [Field K'] (ψ : K ≃+* K') (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : ∀ x, ψ x ∈ O' ↔ x ∈ O) : O ≃+* O' where
  toFun x := ⟨ψ x, (h x).2 x.2⟩
  invFun y := ⟨ψ.symm y, (h _).1 (by simp)⟩
  left_inv x := Subtype.ext (ψ.symm_apply_apply x)
  right_inv y := Subtype.ext (ψ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul ψ (x : K) y)
  map_add' x y := Subtype.ext (map_add ψ (x : K) y)

end NonPolarizableAndCovers.PlaceEqualityTransport
end
end
section

open MvPowerSeries

noncomputable section
namespace NonPolarizableAndCovers
namespace PowerSeriesCoefficientwiseMap
variable {σ O O' : Type} [CommRing O] [CommRing O'] (i : O →+* O')

def coefficientwiseMap₂ (q : O' →+ O) : MvPowerSeries σ O' →+ MvPowerSeries σ O where
  toFun x := fun n => q (coeff n x)
  map_zero' := by ext n; show q (coeff n (0 : MvPowerSeries σ O')) = 0; simp
  map_add' x y := by ext n; show q (coeff n (x + y)) = q (coeff n x) + q (coeff n y); simp

theorem coeff_coefficientwiseMap (q : O' →+ O) (x : MvPowerSeries σ O') (n : σ →₀ ℕ) : coeff n (coefficientwiseMap₂ q x) = q (coeff n x) := rfl

theorem coefficientwiseMap_map_mul [DecidableEq σ] (q : O' →+ O) (hq : ∀ o x, q (i o * x) = o * q x) (b : MvPowerSeries σ O) (x : MvPowerSeries σ O') :
    coefficientwiseMap₂ q (map i b * x) = b * coefficientwiseMap₂ q x := by
  ext n
  rw [coeff_coefficientwiseMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_map, hq, coeff_coefficientwiseMap]

theorem coeffwiseMap_C [DecidableEq σ] (q : O' →+ O) (o : O') : coefficientwiseMap₂ q (C o : MvPowerSeries σ O') = C (q o) := by
  ext n
  rw [coeff_coefficientwiseMap, coeff_C, coeff_C]
  split_ifs <;> simp

theorem eq_sum_coefficientwiseMap {d : ℕ} (e : Fin d → O') (q : Fin d → O' →+ O) (hs : ∀ x, x = ∑ k, i (q k x) * e k)
    (x : MvPowerSeries σ O') : x = ∑ k, C (e k) * map i (coefficientwiseMap₂ (q k) x) := by
  ext n
  rw [map_sum]
  refine (hs _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [coeff_C_mul, coeff_map, coeff_coefficientwiseMap, mul_comm]

end PowerSeriesCoefficientwiseMap
end NonPolarizableAndCovers
end
end
section

open MvPowerSeries NonPolarizableAndCovers.PowerSeriesCoefficientwiseMap

noncomputable section
namespace NonPolarizableAndCovers
namespace PowerSeriesRingHom
variable {σ O O' T : Type} [DecidableEq σ] [CommRing O] [CommRing O'] [CommRing T] (i : O →+* O') (c : O' →+* T)
  (f : MvPowerSeries σ O →+* T) {d : ℕ} (e : Fin d → O') (q : Fin d → O' →+ O)

def coefficientExtension₃ (x : MvPowerSeries σ O') : T := ∑ k, c (e k) * f (coefficientwiseMap₂ (q k) x)

variable {i c f e q}
variable (hf : ∀ o, f (C o) = c (i o)) (hq : ∀ k o x, q k (i o * x) = o * q k x) (hs : ∀ x, x = ∑ k, i (q k x) * e k)
include hs

theorem keyS (a : O') : ∑ k, c (e k) * c (i (q k a)) = c a := by
  conv_rhs => rw [hs a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, mul_comm]

include hq in
theorem pmul (j : Fin d) (x y : MvPowerSeries σ O') :
    coefficientwiseMap₂ (q j) (x * y) = ∑ k, ∑ k', coefficientwiseMap₂ (q k) x * coefficientwiseMap₂ (q k') y * C (q j (e k * e k')) := by
  conv_lhs => rw [eq_sum_coefficientwiseMap i e q hs x, eq_sum_coefficientwiseMap i e q hs y, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have h1 : C (e k) * map i (coefficientwiseMap₂ (q k) x) * (C (e k') * map i (coefficientwiseMap₂ (q k') y)) =
      map i (coefficientwiseMap₂ (q k) x * coefficientwiseMap₂ (q k') y) * C (e k * e k') := by
    rw [map_mul, map_mul]; ring
  rw [h1, coefficientwiseMap_map_mul i (q j) (hq j), coeffwiseMap_C]

include hf hq in
theorem coefficientExtension_mul (x y : MvPowerSeries σ O') : coefficientExtension₃ c f e q (x * y) = coefficientExtension₃ c f e q x * coefficientExtension₃ c f e q y := by
  unfold coefficientExtension₃
  conv_lhs => simp only [pmul hq hs, map_sum, map_mul, hf, Finset.mul_sum]
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k' _ => ?_
  have h2 := keyS (c := c) hs (e k * e k')
  rw [map_mul] at h2
  calc ∑ j, c (e j) * (f (coefficientwiseMap₂ (q k) x) * f (coefficientwiseMap₂ (q k') y) * c (i (q j (e k * e k'))))
      = f (coefficientwiseMap₂ (q k) x) * f (coefficientwiseMap₂ (q k') y) * ∑ j, c (e j) * c (i (q j (e k * e k'))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [h2]; ring

include hf in
theorem coefficientExtension_C (o : O') : coefficientExtension₃ c f e q (C o) = c o := by
  unfold coefficientExtension₃
  simp only [coeffwiseMap_C, hf]
  exact keyS hs o

include hf hq in
theorem coefficientExtension_map (b : MvPowerSeries σ O) : coefficientExtension₃ c f e q (map i b) = f b := by
  unfold coefficientExtension₃
  have h1 : ∀ k, coefficientwiseMap₂ (q k) (map i b) = b * C (q k 1) := fun k => by
    rw [← coeffwiseMap_C, ← coefficientwiseMap_map_mul i (q k) (hq k), map_one, mul_one]
  simp only [h1, map_mul, hf]
  calc ∑ k, c (e k) * (f b * c (i (q k 1))) = f b * ∑ k, c (e k) * c (i (q k 1)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = f b := by rw [keyS (c := c) hs, map_one, mul_one]

def gRing : MvPowerSeries σ O' →+* T where
  toFun := coefficientExtension₃ c f e q
  map_one' := by rw [← map_one (C (σ := σ) (R := O')), coefficientExtension_C hf hs, map_one]
  map_mul' := coefficientExtension_mul hf hq hs
  map_zero' := by simp [coefficientExtension₃]
  map_add' x y := by simp only [coefficientExtension₃, map_add, mul_add, Finset.sum_add_distrib]

end PowerSeriesRingHom
end NonPolarizableAndCovers
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace NonPolarizableAndCovers.LevelIsogenyConditions
open UnitaryShimuraModels UnitaryShimuraModels.AbS
variable {k : Type} [Field k] [NumberField k] {D : Dat k}
def IsLevelImageBy {Ω : Type} [Field Ω] {s : 𝓞 k →+* Ω} (i : Lev D) (p : InfiniteLevelPoint₂ D s) (u : NaiveModuliObject₂ i Ω) (θ : Hom p.X u.X) : Prop :=
  IsIso (Hom.m θ) ∧ IsOrderLinearHom p.i u.ι θ ∧ LocallyIsomorphicOnBase p.X (pb (Hom.m θ) u.u.pol) (tp p.L i.t) ∧
    (∀ j, (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.u.P j).1) ∧
    ∀ r, (p.μ.η (i.x r)).1 ≫ Hom.m θ = spm (algebraMap Ω Ω) ≫ (u.Q r).1
end NonPolarizableAndCovers.LevelIsogenyConditions
end
end
