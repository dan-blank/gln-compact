import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Matrix PowerSeries ProPGrothendieck.SurfaceGroupOuterActions.A
abbrev doubledSquareMatrix (A : Type) (g : ℕ) : Type := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) A
variable {F : Type} [Field F] {g : ℕ}
variable {Γ : Type} [Group Γ] (ρ : Γ →* doubledSquareMatrix F⟦X⟧ g)
variable {ρ} {u : Γ} {m : ℕ}
end ProPGrothendieck.MarkedExtensions₂.B
