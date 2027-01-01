import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Abelian C] [Category M] [Abelian M] {δ : C → ℝ} {E O P Q T X : C} {A η θ : ℝ} {R : Type*} [Ring R] {ξ : R}
  {S : Set R}

section
variable (u : End E) (f : E ⟶ T) (l : ℕ)

abbrev kernelOrbitInclusion : kernel (orbit u f (l + 1)) ⟶ kernel (orbit u f l) := kernel.lift _ (kernel.ι _) (comp_orbit_succ.1 (kernel.condition _)).1

theorem kernelOrbitInclusion_comp : kernelOrbitInclusion u f l ≫ kernel.ι _ ≫ u ≫ orbit u f l = 0 := by simpa using (comp_orbit_succ.1 (kernel.condition (orbit u f (l + 1)))).2

instance : Mono (cokernel.desc _ _ (kernelOrbitInclusion_comp u f l)) := (exact_of_lift (S := .mk _ _ (kernelOrbitInclusion_comp u f l)) fun t e =>
  ⟨kernel.lift _ (t ≫ kernel.ι _) (comp_orbit_succ.2 ⟨by simp, by simpa using e⟩), by dsimp; ext; simp⟩).mono_cokernelDesc

end

@[simps -isSimp] def both : (Bool → End P) →+* End (P ⊞ P) where
  toFun a := biprod.map (a true) (a false)
  map_one' := show biprod.map (𝟙 P) (𝟙 P) = 𝟙 _ by apply biprod.hom_ext <;> simp
  map_mul' a b := show biprod.map (b true ≫ a true) (b false ≫ a false) = biprod.map _ _ ≫ biprod.map _ _ by apply biprod.hom_ext <;> simp
  map_zero' := show biprod.map (0 : P ⟶ P) (0 : P ⟶ P) = 0 by apply biprod.hom_ext <;> simp
  map_add' a b := (fun a b c d : P ⟶ P => show biprod.map (a + b) (c + d) = biprod.map a c + biprod.map b d by apply biprod.hom_ext <;> simp)
    (a true) (b true) (a false) (b false)

variable [SemiLength C] [SemiLength M] {K : C ⥤ M} [K.Additive]

structure IsRows (K : C ⥤ M) [K.Additive] (δ : C → ℝ) (A : ℝ) : Prop where
  add : IsAdditive δ
  nonneg : 0 ≤ A
  right {S : ShortComplex C} : S.ShortExact → (S.map K).Exact ∧ Epi (K.map S.g)
  mono {S : ShortComplex C} : S.ShortExact → Floor δ 0 S.X₃ → Mono (K.map S.f)
  le {Y : C} {b c : ℝ} : Floor δ b Y → Ceil δ c Y → len (K.obj Y) ≤ A * (len Y + b + c)
  ge (Y : C) : len Y ≤ len (K.obj Y)

namespace IsRows
variable (h : IsRows K δ A)
include h

theorem exact {S : ShortComplex C} (s : S.ShortExact) (f : Floor δ 0 S.X₃) : (S.map K).ShortExact := .mk' (h.right s).1 (h.mono s f) (h.right s).2

variable (t : Floor δ 0 T) (u : End E) (f : E ⟶ T)
include t

end IsRows
end FormsAsCovers.GenericFibreTheory
