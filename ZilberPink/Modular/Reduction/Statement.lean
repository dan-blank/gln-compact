import Mathlib
import ZilberPink.Modular.Statement
import ZilberPink.ModularCurves.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModular.Z

open ZilberPinkModularCurves (ModRel IsCMValue ComplexZeroSet Qb)

noncomputable section

abbrev hyp : Filter ℕ := (Filter.hyperfilter ℕ : Filter ℕ)

abbrev Star (β : Type) : Type := hyp.Germ β

def starHom {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Star A →+* Star B where
  toFun := Filter.Germ.map f
  map_one' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun _ => f.map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => f.map_add (u m) (v m))

abbrev OpenUnitInterval : Type := Set.Ioo (0 : ℝ) 1

def AnalyticOnUnitIntervalSet : Set (OpenUnitInterval → ℂ) :=
  {f | ∃ F : ℝ → ℂ, AnalyticOnNhd ℝ F (Set.Ioo 0 1) ∧ ∀ t : OpenUnitInterval, f t = F t}

def AnalyticOnUnitIntervalAlgebra : Subalgebra ℂ (OpenUnitInterval → ℂ) where
  carrier := AnalyticOnUnitIntervalSet
  mul_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t * G t, hF.mul hG, fun t => by simp only [Pi.mul_apply, hf, hg]⟩
  add_mem' := by
    rintro f g ⟨F, hF, hf⟩ ⟨G, hG, hg⟩
    exact ⟨fun t => F t + G t, hF.add hG, fun t => by simp only [Pi.add_apply, hf, hg]⟩
  algebraMap_mem' := fun c => ⟨fun _ => c, analyticOnNhd_const, fun _ => rfl⟩

def R3a : Prop := IsDomain AnalyticOnUnitIntervalAlgebra

def PointSpecialDimLe {n : ℕ} (x : Fin n → ℂ) (r : ℕ) : Prop := ZilberPinkModular.LiesInSpecialDimLe {x} r

def Shape {n : ℕ} (T Cm : Finset (Fin n)) (a : Fin n → Fin n) (y : Fin n → ℂ) : Prop :=
  (∀ i, i ∈ Cm ↔ IsCMValue (y i)) ∧ (∀ i ∈ Cm, a i = i) ∧ (∀ i ∈ T, a i = i) ∧
    ∀ i, i ∉ Cm → a i ∈ T ∧ a i ∉ Cm ∧ ∃ N : ℕ, ModRel N (y (a i)) (y i)

open Classical in
def mapPolysToComplex {n : ℕ} {K0 : IntermediateField ℚ ℂ} (Gs : Finset (MvPolynomial (Fin n) K0)) :
    Finset (MvPolynomial (Fin n) ℂ) :=
  Gs.image (MvPolynomial.map (algebraMap K0 ℂ))

def LargeOrbitBoundWith (c κ : ℝ) : Prop :=
  1 ≤ κ ∧ 1 ≤ c ∧ ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
    (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCMValue x → ModRel N x y →
        (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
      ∀ x : ℂ, x ∈ F → IsCMValue x →
        ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ ModRel N x x

end

end ZilberPinkModular.Z
