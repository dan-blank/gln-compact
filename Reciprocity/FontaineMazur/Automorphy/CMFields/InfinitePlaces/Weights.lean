import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.BaseChange
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Traces
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Hecke
import Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.Algebraic

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.CMFields

open Character Character.Euler Traces.Galois Completion Parameters Local.Parameters Serre.Tate

theorem exists_extension_embedding {K Ω L : Type} [Field K] [Field Ω] [Field L] [IsAlgClosed L] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (φ : K →+* L) :
    ∃ e : Ω →+* L, e.comp (algebraMap K Ω) = φ :=
  let _ := φ.toAlgebra
  ⟨_, (IsAlgClosed.lift : Ω →ₐ[K] L).comp_algebraMap⟩

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r w n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ}

variable [Borrowed] [Correspondence] [Modularity] [Inputs.EllipticCurves]

end FontaineMazurTheory.Automorphy.CMFields
