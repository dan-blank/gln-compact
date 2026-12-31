import GaussianModel.FormsAsCovers.ShearedStability.StableValues.Defs

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Real RamanujanBound ZeroObject

variable {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive] [Pretriangulated V]

def biproductOption {ι : Type} [Finite ι] (F : Option ι → V) : ⨁ F ≅ F none ⊞ ⨁ fun i => F (some i) where
  hom := biprod.lift (biproduct.π F none) (biproduct.lift fun i => biproduct.π F (some i))
  inv := biproduct.lift fun | none => biprod.fst | some i => biprod.snd ≫ biproduct.π (fun i => F (some i)) i
  hom_inv_id := biproduct.hom_ext _ _ (by rintro (_ | _) <;> simp)
  inv_hom_id := biprod.hom_ext _ _ (by simp) (biproduct.hom_ext _ _ (by simp))

namespace Cond

theorem below.shift {S : Cond V} {X : V} {a θ : ℝ} (h : S.below a X) (n : ℤ) (l : a ≤ θ + n * π := by angles) : S.below θ (X⟦n⟧) :=
  below.of_iso ⟨_, h.snd.shift n l⟩ ((S.P.ι.commShiftIso n).app ⟨X, h.fst⟩)

variable [IsTriangulated V] (S : Cond V)

theorem sum (ι : Type) [Fintype ι] : ∀ F : ι → V, (∀ i, S.P (F i)) →
    S.P (⨁ F) ∧ S.Z (⨁ F) = ∑ i, S.Z (F i) ∧ S.mass (⨁ F) ≤ ∑ i, S.mass (F i) := by
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ F : ι → V, (∀ i, S.P (F i)) →
    S.P (⨁ F) ∧ S.Z (⨁ F) = ∑ i, S.Z (F i) ∧ S.mass (⨁ F) ≤ ∑ i, S.mass (F i)) (fun α β _ e k F h => ?_) (fun F _ => ?_) (fun α _ k F h => ?_) ι
  · let := Fintype.ofEquiv β e.symm
    have i : (⨁ fun a => F (e a)) ≅ ⨁ F := biproduct.reindex e F
    rw [← e.sum_comp, ← e.sum_comp, ← S.Z_iso i, ← S.mass_iso i]
    exact (k _ fun _ => h _).imp_left (S.P.prop_of_iso i)
  · have z : IsZero (⨁ F) := (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ nofun)
    simp [S.Z_zero z, S.mass_zero z, S.P.prop_of_isZero z]
  · have t := (IsExt.biprod ..).iso₂ (biproductOption F).symm
    obtain ⟨p, z, m⟩ := k _ fun i => h (some i)
    rw [Fintype.sum_option, Fintype.sum_option, ← z]
    exact ⟨mem₂ _ t (h _) p, S.Z_add t (h _) p, by linarith [S.mass_le₂ t (h _) p]⟩

end Cond
end FormsAsCovers.Shear
