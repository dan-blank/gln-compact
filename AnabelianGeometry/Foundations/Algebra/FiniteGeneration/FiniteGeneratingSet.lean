import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.ExistenceStatement

noncomputable section

namespace PadicSections
namespace G
namespace TeichmullerFiniteGenerators

open KummerReductionSourceData

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

def teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) : Set (PadicAlgCl p) :=
  om.om '' {x | x ^ q = x} ∪ {1}

theorem teichmullerFixedPointSet_finite (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) : (teichmullerFixedPointSet om q).Finite := by
  have h0 : (Polynomial.X ^ q - Polynomial.X : Polynomial (AlgebraicClosure k)) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero _ (by omega)
  have hS : ({x | x ^ q = x} : Set (AlgebraicClosure k)).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot h0).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    simp [Polynomial.IsRoot, hx]
  exact (hS.image _).union (Set.finite_singleton _)

def teichmullerFixedPointSubmonoid (om : TeichmullerMapData k p) (q : ℕ) : Submonoid (PadicAlgCl p) where
  carrier := teichmullerFixedPointSet om q
  one_mem' := Or.inr rfl
  mul_mem' := by
    rintro a b (⟨x, hx, rfl⟩ | ha) (⟨y, hy, rfl⟩ | hb)
    · left
      refine ⟨x * y, ?_, (om.mul x y)⟩
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      rw [mul_pow, hx, hy]
    · rw [Set.mem_singleton_iff] at hb; subst hb; rw [mul_one]; exact Or.inl ⟨x, hx, rfl⟩
    · rw [Set.mem_singleton_iff] at ha; subst ha; rw [one_mul]; exact Or.inl ⟨y, hy, rfl⟩
    · rw [Set.mem_singleton_iff] at ha hb; subst ha; subst hb; rw [one_mul]; exact Or.inr rfl

theorem mem_ring_of_mem_teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) (a : PadicAlgCl p) (ha : a ∈ teichmullerFixedPointSet om q) :
    a ∈ TeichmullerWittSubring k om q := by
  rcases ha with ha | ha
  · exact Subring.subset_closure (Or.inr ha)
  · rw [Set.mem_singleton_iff] at ha; subst ha; exact (TeichmullerWittSubring k om q).one_mem


def padicIntToAlgCl₂ : ℤ_[p] →+* PadicAlgCl p := (algebraMap ℚ_[p] (PadicAlgCl p)).comp PadicInt.Coe.ringHom

theorem padicIntToAlgCl_apply (x : ℤ_[p]) : padicIntToAlgCl₂ x = ((x : ℚ_[p]) : PadicAlgCl p) := rfl

theorem mem_span_teichmullerFixedPointSet (om : TeichmullerMapData k p) (q : ℕ) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om q) :
    letI : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
    x ∈ Submodule.span ℤ_[p] (teichmullerFixedPointSet om q) := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
  have h1 : TeichmullerWittSubring k om q ≤ (Algebra.adjoin ℤ_[p] (om.om '' {x | x ^ q = x})).toSubring := by
    unfold TeichmullerWittSubring
    rw [Subring.closure_le]
    rintro y (⟨z, -, rfl⟩ | hy)
    · exact Subalgebra.algebraMap_mem _ z
    · exact Algebra.subset_adjoin hy
  have h2 : x ∈ Subalgebra.toSubmodule (Algebra.adjoin ℤ_[p] (om.om '' {x | x ^ q = x})) := h1 hx
  rw [Algebra.adjoin_eq_span] at h2
  refine Submodule.span_mono ?_ h2
  exact Submonoid.closure_le (S := teichmullerFixedPointSubmonoid om q) |>.mpr (fun y hy => Or.inl hy)


theorem exists_sum_teichmullerFixedPointSet_eq (om : TeichmullerMapData k p) (q : ℕ) (hq : 2 ≤ q) (x : PadicAlgCl p) (hx : x ∈ TeichmullerWittSubring k om q) :
    ∃ f : PadicAlgCl p → ℤ_[p], ∑ a ∈ (teichmullerFixedPointSet_finite om q hq).toFinset, padicIntToAlgCl₂ (f a) * a = x := by
  let _ : Algebra ℤ_[p] (PadicAlgCl p) := (padicIntToAlgCl₂ (p := p)).toAlgebra
  have h := mem_span_teichmullerFixedPointSet om q x hx
  rw [← (teichmullerFixedPointSet_finite om q hq).coe_toFinset, Submodule.mem_span_finset] at h
  obtain ⟨f, -, hf⟩ := h
  exact ⟨f, by rw [← hf]; rfl⟩

end TeichmullerFiniteGenerators
end G
end PadicSections
