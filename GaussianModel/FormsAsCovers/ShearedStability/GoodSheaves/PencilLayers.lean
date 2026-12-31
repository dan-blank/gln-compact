import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
namespace FormsAsCovers.Shear.Good
open CategoryTheory Limits Set RamanujanBound

variable {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {δ : C → ℝ} {δ' : C' → ℝ} {E O S T X : C} {ξ u z : End E} {n : ℕ}
  {b s m ρ κ w : ℝ}

structure IsSpan (ι : X ⟶ E) (u z : End E) (p q : X ⟶ S) (j : S ⟶ E) : Prop where
  mono : Mono j
  left : p ≫ j = ι ≫ u
  right : q ≫ j = ι ≫ z
  epi {T : C} (t : S ⟶ T) : p ≫ t = 0 → q ≫ t = 0 → t = 0

theorem IsSpan.symm {ι : X ⟶ E} {p q : X ⟶ S} {j} (h : IsSpan ι u z p q j) : IsSpan ι z u q p j := ⟨h.1, h.3, h.2, fun t a b => h.4 t b a⟩

theorem exists_span (ι : X ⟶ E) (u z : End E) : ∃ (S : C) (p q : X ⟶ S) (j : S ⟶ E), IsSpan ι u z p q j :=
  ⟨_, biprod.inl ≫ factorThruImage _, biprod.inr ≫ factorThruImage _, image.ι (biprod.desc (ι ≫ u) (ι ≫ z)), inferInstance, by simp, by simp,
    fun t a b => zero_of_epi_comp (factorThruImage _) (by ext <;> simp_all)⟩

end FormsAsCovers.Shear.Good
