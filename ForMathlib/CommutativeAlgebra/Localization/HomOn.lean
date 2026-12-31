import ForMathlib.Compatibility02.Lemmas

variable {R K F S ι : Type*} [CommRing R] [SetLike S K]

structure IsRingHomOn [CommRing K] [CommRing F] (z : K → F) (A : S) : Prop where
  map_one : z 1 = 1
  map_add {f g : K} : f ∈ A → g ∈ A → z (f + g) = z f + z g
  map_mul {f g : K} : f ∈ A → g ∈ A → z (f * g) = z f * z g

variable (R) in
structure IsAlgHomOn [CommRing K] [CommRing F] [Algebra R K] [Algebra R F] (z : K → F) (A : S) :
    Prop extends IsRingHomOn z A where
  algebraMap_mem (c : R) : algebraMap R K c ∈ A
  map_algebraMap (c : R) : z (algebraMap R K c) = algebraMap R F c

namespace IsRingHomOn

section Ring

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f g : K}

theorem of_ringHom (ψ : A →+* F) (eq : ∀ a : A, z a = ψ a) : IsRingHomOn z A where
  map_one := (eq 1).trans ψ.map_one
  map_add {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_add, ← eq, AddMemClass.coe_add]
  map_mul {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_mul, ← eq, MulMemClass.coe_mul]

variable (h : IsRingHomOn z A)

def toRingHom : A →+* F :=
  RingHom.mk' ⟨⟨fun f ↦ z f, h.map_one⟩, fun f g ↦ h.map_mul f.2 g.2⟩ fun f g ↦ h.map_add f.2 g.2

@[simp] theorem toRingHom_apply (f : A) : h.toRingHom f = z f := rfl

include h

theorem map_zero : z 0 = 0 :=
  h.toRingHom.map_zero

theorem map_neg (hf : f ∈ A) : z (-f) = -z f :=
  h.toRingHom.map_neg ⟨f, hf⟩

end Ring

section Field

variable [Field K] [Field F] [SubringClass S K] {z : K → F} {A : S} {f g : K} (h : IsRingHomOn z A)
include h

omit [SubringClass S K] in
theorem map_mul_map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f * z f⁻¹ = 1 := by
  rw [← h.map_mul hf inv, mul_inv_cancel₀ ne, h.map_one]

theorem map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) : z f⁻¹ = (z f)⁻¹ := by
  obtain rfl | ne := eq_or_ne f 0
  · rw [inv_zero, h.map_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (h.map_mul_map_inv hf inv ne)

end Field

end IsRingHomOn

namespace IsAlgHomOn

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f : K}

section Ring

variable [Algebra R K] [Algebra R F]

variable (h : IsAlgHomOn R z A)

def toAlgHom {B : Subalgebra R K} (le : (B : Set K) ⊆ A) : B →ₐ[R] F where
  toFun f := z f
  map_one' := h.map_one
  map_mul' f g := h.map_mul (le f.2) (le g.2)
  map_zero' := h.map_zero
  map_add' f g := h.map_add (le f.2) (le g.2)
  commutes' := h.map_algebraMap

@[simp] theorem toAlgHom_apply {B : Subalgebra R K} (le : (B : Set K) ⊆ A) (f : B) :
    h.toAlgHom le f = z f := rfl

include h

omit [SubringClass S K] in
theorem restrictScalars (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ K] [Algebra R₀ F]
    [IsScalarTower R₀ R K] [IsScalarTower R₀ R F] : IsAlgHomOn R₀ z A where
  __ := h.toIsRingHomOn
  algebraMap_mem c := IsScalarTower.algebraMap_apply R₀ R K c ▸ h.algebraMap_mem _
  map_algebraMap c := by
    rw [IsScalarTower.algebraMap_apply R₀ R K, h.map_algebraMap, ← IsScalarTower.algebraMap_apply]

open MvPolynomial

end Ring

end IsAlgHomOn
