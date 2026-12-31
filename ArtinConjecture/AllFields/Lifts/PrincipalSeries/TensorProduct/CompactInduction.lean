import ArtinConjecture.AllFields.Lifts.PrincipalSeries.Defs
noncomputable section
namespace ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
open CategoryTheory TensorProduct Function
variable {Λ G Y : Type} [CommRing Λ] [Group G] [Group Y] {I : Ideal Λ} {D : Λ} {n m : ℕ} {M V V' B B' : Rep.{0} Λ G} {A A' : Rep.{0} Λ Y}

def Eqv (V V' : Rep.{0} Λ G) (f : V.V →ₗ[Λ] V'.V) : Prop := ∀ g, f ∘ₗ V.ρ g = V'.ρ g ∘ₗ f

def Eqv.hom {f} (h : Eqv V V' f) : V ⟶ V' := Rep.ofHom ⟨f, h⟩

open ArtinAllFields.Cx.Ind (IsInd comb)
variable [TopologicalSpace Y] {H : Subgroup Y} {χ : H →* Λˣ}

end ArtinAllFields.GaloisLifts.Fn.TensorCompactInduction
