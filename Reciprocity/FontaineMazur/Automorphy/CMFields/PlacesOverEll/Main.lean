import Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Existence
import Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Block
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Separation
import Reciprocity.FontaineMazur.Automorphy.CMFields.FinitePlaces.Pure

open NumberField Filter Topology
open scoped Pointwise

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ w r : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {π : AutomorphicRepresentationsGL.UC F} {v : Place F}
  (ρ : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ))

namespace Above

theorem matrixOf_inclusion (g : Gal(CharactersWithLocalConditions.Qb/F)) : matrixOf ρ (inclusion CharactersWithLocalConditions.Qb F g) = (ρ g).val :=
  (AlgEquiv.restrictScalars_injective ℚ).extend_apply _ _ g

theorem isExtended_matrixOf : IsExtended (galois F) (matrixOf ρ) := by
  refine ⟨fun _ no => Function.extend_apply' _ _ _ no, (matrixOf_inclusion ρ 1).trans (by simp), ?_⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_mul, matrixOf_inclusion, matrixOf_inclusion, matrixOf_inclusion, map_mul, Units.val_mul]

theorem extendedTrace_eq_trace : extendedTrace ρ = fun g => (matrixOf ρ g).trace := funext fun g => by
  rcases em (g ∈ galois F) with ⟨g, rfl⟩ | no
  · rw [matrixOf_inclusion, extendedTrace_inclusion]
  · rw [extendedTrace_of_notMem ρ g no, (isExtended_matrixOf ρ).zero g no, Matrix.trace_zero]

theorem exists_deg_neg (x : WeilDeligneTheory.Pt) : ∃ g : x.W, WeilDeligneTheory.deg x.k x.P g < 0 := ⟨⟨_, (WeilDeligneTheory.weil.phi x).1⟩, (WeilDeligneTheory.weil.phi x).2.1.trans_lt (by decide)⟩

end Above

variable {ρ} [Borrowed] [Transfers] [Inputs.EllipticCurves] [Correspondence] [Modularity]

end FontaineMazurTheory.Automorphy.CMFields
