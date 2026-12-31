import GaussianModel.Foundations.Categories.StrictConstants.SingleFactorSections

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T T' U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {f : ι.obj U ⟶ ι.obj U'} {w w' : ℝ≥0} {F G : Subobject (ι.obj U)}
  {X : Subobject (ι.obj (σ.T.obj w ⊗ U))}

variable (σ) in
structure At (Q V : S) (w : ℝ≥0) (F : Subobject (ι.obj U)) (X : Subobject (ι.obj (σ.T.obj w ⊗ U))) : Prop where
  spec : Spectator (ι.obj Q)
  real : Nonempty (Realisation ι Q V)
  good : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)

variable (σ) in
def Has (w) (F : Subobject (ι.obj U)) (X) := ∃ Q V, At σ Q V w F X

theorem Good.has (h : Good σ V w F X) : Has σ w F X :=
  have ⟨a, _⟩ := h
  have ⟨_, _, s, ⟨q⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) V
  ⟨_, _, spec_tensor a.spec s, ⟨.prod (.self a.spec) q⟩, h.good_tensorSubobject ρ⟩

end GaussianFoundations.Cat.Sorts
