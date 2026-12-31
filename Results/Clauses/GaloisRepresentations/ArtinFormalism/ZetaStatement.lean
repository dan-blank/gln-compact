import Functoriality.SmallRank.Statements.ArtinConjecture.Statement

set_option autoImplicit false

open NumberField Complex ArtinSatoTate

noncomputable section
namespace MainClauses.ArithmeticGeometry.Formal

def ForAll (P : ∀ {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] {n : ℕ}, (Gal(L/F) →* GL (Fin n) ℂ) → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] (n : ℕ) (ρ : Gal(L/F) →* GL (Fin n) ℂ), Continuous ρ → P ρ

section
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] {n : ℕ} (ρ : Gal(L/F) →* GL (Fin n) ℂ)
def FiniteImage : Prop := IsOpen (ρ.ker : Set Gal(L/F)) ∧ (Set.range ρ).Finite ∧ ∃ a, ∀ g, (a * ρ g * a⁻¹).val ∈ Matrix.unitaryGroup (Fin n) ℂ
end

end MainClauses.ArithmeticGeometry.Formal
