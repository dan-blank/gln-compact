import ArtinConjecture.SolubleLayers.ZetaCocycles.Form
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctionsDefs
noncomputable section
namespace ArtinSoluble.Z
variable {p : ℕ} [Fact p.Prime]

def K.embOf (F : IntermediateField ℚ Qb) (g : GQ) : F →+* ℂ := Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap F Qb))

open Classical in
def K.typeOf (F : IntermediateField ℚ Qb) [NumberField F] (Φ : Set GQ) : Finset (F →+* ℂ) :=
  {σ | σ ∈ K.embOf F '' Φ}

open Classical in
def periodOf (ι : ℂ →+* ℂ_[p]) (G : Subgroup GQ) (Φ : Set GQ) (g : GQ) : ℂ_[p] :=
  if _ : NumberField (IntermediateField.fixedField G) then
    if h : K.embOf _ g ∈ K.typeOf (IntermediateField.fixedField G) Φ then K.period ι _ ⟨_, h⟩ else 1
  else 1

structure Base.IsStd (B : Base p) : Prop where
  range : Set.range B.ι = Set.range (algebraMap (PadicAlgCl p) ℂ_[p])
  period : B.Ω = periodOf B.ι B.E (B.type false) 1

end ArtinSoluble.Z
