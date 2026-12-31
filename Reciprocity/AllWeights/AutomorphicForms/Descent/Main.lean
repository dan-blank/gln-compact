import Reciprocity.AllWeights.AutomorphicForms.Descent.GaloisCuspFormOfTrace
import Reciprocity.AllWeights.AutomorphicForms.Descent.Statement
import Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric
import Reciprocity.FontaineMazur.Automorphy.CMFields.AttachedRepresentations
import Reciprocity.FontaineMazur.Automorphy.NumberFields.FinitePlaces
import Reciprocity.FontaineMazur.Automorphy.NumberFields.Signs
import Reciprocity.FontaineMazur.Automorphy.NumberFields.Weights

open Filter
open NumberField hiding Place

namespace CuspFormDescent

open FontaineMazurTheory FontaineMazurTheory.Automorphy FontaineMazurTheory.Automorphy.Completion FontaineMazurTheory.Character FontaineMazurTheory.Character.Euler FontaineMazurTheory.Traces.Galois

open CMFields in
theorem exists_isAttached [Borrowed] {ℓ w : ℕ} [Fact ℓ.Prime] {bad : Finset ℕ} (σ : PadicAlgCl ℓ ≃+* ℂ) {F : CharactersWithLocalConditions.Fld} [NumberField F]
    {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} (laws : setting.Laws) (h : IsArithmetic bad (galois F) w τ) (irr : IsIrreducibleTrace (galois F) τ) :
    ∃ π : AutomorphicRepresentationsGL.UC F, IsAttached σ.toRingHom w τ π := by
  obtain ⟨f, Z, hZ, sat⟩ := exists_form_of_trace σ laws h irr
  obtain ⟨π, α, unitary, hα⟩ := Bridges.exists_cusp f.pos f.cusp
  exact ⟨⟨⟨f.n, π⟩, f.pos, unitary⟩, Z, hZ, sat.mono fun v k => ⟨α v, hα v _ k⟩⟩

end CuspFormDescent
