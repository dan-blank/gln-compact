import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.UnramifiedHeckeOperators
import Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.PureTensors
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ}
variable [NeZero n]
def sq {A : Type} [CommRing A] (x : Fin n → A) : Sym n A := ⟨of fun i j => x i * x j, by ext i j; simp [mul_comm]⟩
variable (v : Pf F S0)
open Classical in
def sing (y : Fv F v.1) : AA F S0 := (0, Af.mk' (fun u => Pi.single (M := fun u : Pf F S0 => Fv F u.1) v y u)
  ((eventually_cofinite_ne v).mono fun u hu => by simp [Pi.single_eq_of_ne hu]))
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ComplexConjugate ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis.Red AdelicThetaCover
open CellEstimates.MirabolicSeriesAndConstantTerms (rowGrp Col NN map_rowGrp)
variable {n : ℕ} {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
  {Φ : GG F S0 n → ℂ} {χ : AddChar (AA F S0) ℂ} [NeZero n] {v : Pf F S0}
variable (v) in
def eV : GL (Fin n) (Fv F v.1) →* GG F S0 n := (MonoidHom.inr _ _).comp (embL v)
theorem eV_cont : Continuous (eV (n := n) v) := continuous_const.prodMk (continuous_finitePlaceEmbeddingGL v)
def st : GG F S0 n →* GG F S0 n := starGLHom.prodMap starGLHom
theorem st_cont : Continuous (st : GG F S0 n → _) := starGL_cont.prodMap starGL_cont
theorem st_rat (γ : GL (Fin n) F) : st (rationalToAdelicGL₃ γ : GG F S0 n) = rationalToAdelicGL₃ (starGL γ) :=
  Prod.ext (map_starGL _ _).symm (map_starGL _ _).symm
theorem Aut.st (h : Aut Φ) : Aut fun g => Φ (st g) :=
  ⟨h.1.comp st_cont, fun γ g => by simp only [map_mul, st_rat, h.2]⟩
end LocalHarmonicAnalysis.Four
end
end
