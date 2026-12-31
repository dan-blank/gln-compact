import GaussianModel.SteinbergRankThree.Frobenius.Lattices.SmallRankInclusions

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

section
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ))

theorem relPreimage_image_sup (X : L.Sub ι) (Y) : R.relPreimage (R.relImage X ⊔ Y) ≤ X ⊔ R.relPreimage Y := fun v h => by
  obtain ⟨_, k, r⟩ := mem_relPreimage.1 h
  obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 k
  obtain ⟨u, m, s⟩ := mem_relImage.1 m
  exact Lin.Sub.mem_sup.2 ⟨u, m, v - u, mem_relPreimage.2 ⟨b, n, by simpa using r.sub s⟩, by simp⟩

end

variable {Ω : Lin} [Tensor Ω] [ValuedField Ω] {Λ Λ' Λ₀ Λ₁ E Γ Y Z : Ω.Mod Unit} {A A' : Ω.Sub Unit} {S : Ω.Sub (Unit ⊕ Unit)} {b s e : ℝ}

structure Pushes (S : Ω.Sub (Unit ⊕ Unit)) (A A' : Ω.Sub Unit) (Λ Λ' Λ₀ Λ₁ Γ : Ω.Mod Unit) (b e : ℝ) : Prop where
  le : Λ₀ ≤ Λ
  upper : Λ₁ ≤ Λ₀
  lower : twist b Λ₀ ≤ Λ₁
  source : Λ₀ ≤ (sub S).relPreimage Γ
  first : lack Λ (Λ₀ ⊔ sub A) ≤ e
  second : lack Λ' (Λ₁ ⊔ sub A) ≤ e
  back : lack Λ₁ (Λ' ⊔ sub A) ≤ e
  onto : lack Γ ((sub S).relImage Λ₀ ⊔ sub A') ≤ e
  preimage : exc (S.relPreimage A') A ≤ e
  image : exc (S.relImage A) A' ≤ e

namespace Pushes
variable (h : Pushes S A A' Λ Λ' Λ₀ Λ₁ Γ b e)
include h

local notation "Γ'" => Lin.Sub.relImage (sub S) Λ₁ ⊔ twist b Γ

theorem onto_twist (t) : lack (twist t Γ) ((sub S).relImage (twist t Λ₀) ⊔ sub A') ≤ e := by simpa using (lack_twist t ..).trans_le h.onto

theorem pull : lack ((sub S).relPreimage (Γ' ⊔ sub A')) (Λ' ⊔ sub A) ≤ 3 * e := by
  have a : lack (Γ' ⊔ sub A') ((sub S).relImage Λ₁ ⊔ sub A') ≤ e := by
    grw [sup_right_comm, sup_comm, lack_sup, ← h.lower, h.onto_twist]
  have c : lack ((sub S).relPreimage (sub A')) (Λ' ⊔ sub A) ≤ e := by grw [← le_sup_right, ← Hom.map_relPreimage, lack_sub, h.preimage]
  grw [lack_triangle _ ((sub S).relPreimage ((sub S).relImage Λ₁ ⊔ sub A')), lack_relPreimage_le, a, relPreimage_image_sup, lack_sup_le, h.back, c]
  linarith

end Pushes
end SteinbergRankThree.Frobenius
