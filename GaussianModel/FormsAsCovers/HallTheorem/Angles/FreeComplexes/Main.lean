import GaussianModel.FormsAsCovers.HallTheorem.Angles.FreeComplexes.CastelnuovoMumfordPresentation

noncomputable section

namespace FormsAsCovers.Hall.Angles.Free

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large

attribute [local instance] Abelian.hasFiniteBiproducts

variable {V G : Type} [Fintype V] [DecidableEq V] [AddCommGroup G] [DecidableEq G] [PartialOrder G] [IsOrderedAddMonoid G] {ω : V → G}
  [GradedRing (Deg ω)] [Height ω] {r : ℕ} {𝔸 : Axes (Deg ω) r} {R : Type} [Ring R] [BigLength R] {a b d : G}
  [Cells 𝔸] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → MvPolynomial V ℤ} {Y : 𝔸.Mod R} {W T : Val R}

abbrev compHom {A B C : Pencil ι (Val R)} (u : A.Hom B) (v : B.Hom C) : A.Hom C :=
  ⟨u.src ≫ v.src, u.tgt ≫ v.tgt, fun i => by simp [reassoc_of% u.comm i, v.comm]⟩

variable (𝔸 d x κ) [LocallyFiniteOrder G] [Spans 𝔸 x]

end FormsAsCovers.Hall.Angles.Free
