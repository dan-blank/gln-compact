import ArtinConjecture.AllFields.Assembly.NullHomotopy.GroupChains
import ArtinConjecture.AllFields.Assembly.NullHomotopy.FreeComplex
import ArtinConjecture.AllFields.Assembly.NullHomotopy.Koszul
noncomputable section
open CategoryTheory MonoidalCategory
namespace ArtinAllFields.Top
open HomotopyCayleyHamilton
variable {Λ Γ : Type} [CommRing Λ] [Group Γ] {P P' P'' : Rep.{0} Λ Γ} {k : ℕ}

theorem Null.add {φ ψ : P ⟶ P'} (h : Null φ k) (h' : Null ψ k) : Null (φ + ψ) k := by
  obtain ⟨a, a', e⟩ := null_iff.1 h
  obtain ⟨b, b', e'⟩ := null_iff.1 h'
  refine null_iff.2 ⟨a + b, a' + b', fun x => ?_⟩
  rw [show cm (φ + ψ) k x = cm φ k x + cm ψ k x by ext; rfl, e, e']
  simp; abel
theorem Null.homology {φ : P ⟶ P'} (h : Null φ k) : (groupHomology.functor Λ Γ k).map φ = 0 := homologyMap_eq_zero_of_isNullHomotopicInDegree h

end ArtinAllFields.Top
