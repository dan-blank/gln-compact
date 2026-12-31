import Mathlib
noncomputable section
namespace ArtinAllFields.Top.HomotopyCayleyHamilton

variable {Λ J : Type} [CommRing Λ] [DecidableEq J]
local notation "𝔹" => AddMonoidAlgebra Λ (J → ℤ)

variable (Λ) in
def mon (v : J → ℤ) : 𝔹 := AddMonoidAlgebra.single v 1

omit [DecidableEq J] in
theorem mon_add (v w : J → ℤ) : mon Λ (v + w) = mon Λ v * mon Λ w := by simp [mon, AddMonoidAlgebra.single_mul_single]
omit [DecidableEq J] in
@[simp] theorem mon_zero : mon Λ (0 : J → ℤ) = 1 := rfl

variable {P M : Type} [AddCommGroup P] [Module Λ P] [Module (AddMonoidAlgebra Λ (J → ℤ)) P] [IsScalarTower Λ (AddMonoidAlgebra Λ (J → ℤ)) P]
  [AddCommGroup M] [Module Λ M] [Module (AddMonoidAlgebra Λ (J → ℤ)) M] [IsScalarTower Λ (AddMonoidAlgebra Λ (J → ℤ)) M]

def Lin (S : Finset J) (h : P →ₗ[Λ] M) : Prop := ∀ j ∈ S, ∀ x, h (mon Λ (Pi.single j 1) • x) = mon Λ (Pi.single j 1) • h x

theorem Lin.map_smul [Fintype J] {h : P →ₗ[Λ] M} (hh : Lin (Finset.univ : Finset J) h) (c : 𝔹) (x : P) : h (c • x) = c • h x := by
  let H : AddSubgroup (J → ℤ) :=
    { carrier := {v | ∀ x, h (mon Λ v • x) = mon Λ v • h x}
      zero_mem' := by simp
      add_mem' := fun {v w} hv hw x => by rw [mon_add, mul_smul, hv, hw, mul_smul]
      neg_mem' := fun {v} hv x => by
        simpa [smul_smul, ← mon_add] using congr(mon Λ (-v) • $(hv (mon Λ (-v) • x))).symm }
  have hH (v) : v ∈ H := by
    have : v = ∑ j, v j • (Pi.single j 1 : J → ℤ) := by ext; simp [Pi.single_apply]
    rw [this]
    exact H.sum_mem fun j hj => H.zsmul_mem (hh j hj) _
  induction c using AddMonoidAlgebra.induction_on
  next v => exact hH v x
  next a b ha hb => simp [add_smul, ha, hb]
  next r a ha => simp [ha]

end ArtinAllFields.Top.HomotopyCayleyHamilton
