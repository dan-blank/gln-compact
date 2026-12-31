import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good

variable {C M : Type*} [Category C] [Abelian C] [Category M] [Abelian M] {δ : C → ℝ} {E O P Q T X : C} {A η θ : ℝ} {R : Type*} [Ring R] {ξ : R}
  {S : Set R}

section
variable (u : End E) (f : E ⟶ T) (l : ℕ)

abbrev kernelOrbitInclusion : kernel (orbit u f (l + 1)) ⟶ kernel (orbit u f l) := kernel.lift _ (kernel.ι _) (comp_orbit_succ.1 (kernel.condition _)).1

abbrev kernelOrbitShift : kernel (orbit u f (l + 1)) ⟶ kernel (orbit u f l) :=
  kernel.lift _ (kernel.ι _ ≫ u) ((Category.assoc ..).trans (comp_orbit_succ.1 (kernel.condition _)).2)

theorem kernelOrbitInclusion_comp : kernelOrbitInclusion u f l ≫ kernel.ι _ ≫ u ≫ orbit u f l = 0 := by simpa using (comp_orbit_succ.1 (kernel.condition (orbit u f (l + 1)))).2

instance : Mono (cokernel.desc _ _ (kernelOrbitInclusion_comp u f l)) := (exact_of_lift (S := .mk _ _ (kernelOrbitInclusion_comp u f l)) fun t e =>
  ⟨kernel.lift _ (t ≫ kernel.ι _) (comp_orbit_succ.2 ⟨by simp, by simpa using e⟩), by dsimp; ext; simp⟩).mono_cokernelDesc

theorem exists_mono_layer : ∃ m : cokernel (kernelOrbitInclusion u f (l + 1)) ⟶ cokernel (kernelOrbitInclusion u f l), Mono m ∧ cokernel.π _ ≫ m = kernelOrbitShift u f l ≫ cokernel.π _ := by
  have w : kernelOrbitInclusion u f (l + 1) ≫ kernelOrbitShift u f l ≫ cokernel.π (kernelOrbitInclusion u f l) = 0 := by
    rw [reassoc_of% show kernelOrbitInclusion u f (l + 1) ≫ kernelOrbitShift u f l = kernelOrbitShift u f (l + 1) ≫ kernelOrbitInclusion u f l by ext; simp, cokernel.condition, comp_zero]
  refine ⟨_, (exact_of_lift (S := .mk _ _ w) fun t e => ?_).mono_cokernelDesc, cokernel.π_desc ..⟩
  exact ⟨kernel.lift _ (t ≫ kernel.ι _) (comp_orbit_succ.2 ⟨by simp, (Category.assoc ..).symm.trans <| comp_orbit_succ.2
    ⟨by simpa using t ≫= kernelOrbitInclusion_comp u f l, by simpa using e =≫ cokernel.desc _ _ (kernelOrbitInclusion_comp u f l)⟩⟩), by dsimp; ext; simp⟩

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

theorem copies (t : Floor δ 0 T) (l : ℕ) : Floor δ 0 (copies T l) := (t.copies h.add l).mono

variable (t : Floor δ 0 T) (u : End E) (f : E ⟶ T)
include t

theorem floor_layer (l) : Floor δ 0 (cokernel (kernelOrbitInclusion u f l)) := (h.copies t l).sub (cokernel.desc _ _ (kernelOrbitInclusion_comp u f l))

theorem spans (e : Floor δ 0 E) (n : ℕ) :
    ∑ l ∈ .range n, (len (K.obj (cokernel (kernelOrbitInclusion u f l))) - RamanujanBound.rank (K.map (kernelOrbitShift u f l) ≫ K.map (cokernel.π (kernelOrbitInclusion u f l)))) ≤
      A * (len (cokernel (kernelOrbitInclusion u f 0)) + 2 * δ (kernel (orbit u f 0))) := by
  let w (l) := A * (len (cokernel (kernelOrbitInclusion u f l)) + δ (kernel (orbit u f l)) + δ (kernel (orbit u f (l + 1))))
  have pos (l) := e (kernel.ι (orbit u f l)) inferInstance
  have := h.nonneg
  refine (Finset.sum_le_sum (g := fun l => w l - w (l + 1)) fun l _ => ?_).trans ?_
  · obtain ⟨m, _, k⟩ := exists_mono_layer u f l
    have c := ((h.floor_layer t u f l).ceil h.add).quot (cokernel.π m)
    have := (h.right (shortExact_cokernel (kernelOrbitInclusion u f (l + 1)))).2
    have x := len_of_exact (h.right (shortExact_cokernel m)).1
    rw [← K.map_comp, ← k, K.map_comp, rank_epi_comp]
    dsimp at x
    linear_combination x + rank_le_tgt (K.map (cokernel.π m)) + h.le (c.floor h.add) c - A * isAdditive_len.of_mono m + A * h.add.of_mono m -
      A * h.add.of_mono (kernelOrbitInclusion u f l) - A * h.add.of_mono (kernelOrbitInclusion u f (l + 1))
  rw [Finset.sum_range_sub']
  linear_combination A * (pos n + pos (n + 1) + len_nonneg (cokernel (kernelOrbitInclusion u f n)) + h.floor_layer t u f 0 (𝟙 _) inferInstance -
    h.add.of_mono (kernelOrbitInclusion u f 0))

end IsRows
end FormsAsCovers.GenericFibreTheory
