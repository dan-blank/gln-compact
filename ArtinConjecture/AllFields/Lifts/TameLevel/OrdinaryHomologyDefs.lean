import ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import ArtinConjecture.AllFields.Assembly.ConstantLimitField
noncomputable section
open CategoryTheory NumberField
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq localToAdelicGL)
namespace ArtinAllFields.Top
section
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Λ Ω : Type} [CommRing Λ] [CommRing Ω] (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M]

def heckeUniformizer (v : Pl K) : (Fv K v)ˣ := Classical.epsilon Loc.IsUniformizer

variable {M} in
def torusT (v : Pl K) (i : Fin N) (f : GLa K N → M) (g : GLa K N) : M := f (g * localToAdelicGL v (Loc.diag (Pi.mulSingle i (heckeUniformizer v)))⁻¹)

namespace Chr
def opT (T : MvPolynomial (Pl K × Fin N) Λ) : End (c.rep M) :=
  if h : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then torusT v i f.1 else hecke v i f.1 then h.choose T else 1

end Chr
end

open ArtinSoluble Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {n : ℕ} {O Ω : Type} [CommRing O] [Algebra ℤ_[p] O] [Field Ω]

end ArtinAllFields.Top
