import GaussianModel.SteinbergForms.Automorphic.VirtualCovers
import GaussianModel.SteinbergForms.Automorphic.StrongMultiplicityOne
import GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors

noncomputable section
namespace SteinbergForms.Analysis
open Filter Topology Finset LanglandsGroupTheory Automorphic.Curve Classical
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place pnorm)
open GaussianFoundations.HeckeCharacters₂ (Power size eventually_re)
open Complex (I exp)

variable {F : Type} [Field F] [NumberField F] {α : Place F → Multiset ℂ} {S : Finset (Place F)} {s y : ℂ}

theorem eventually_outside {ι : Type} {P : ι → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ S : Finset ι in atTop, ∀ v ∉ S, P v :=
  (eventually_ge_atTop (eventually_cofinite.1 h).toFinset).mono fun _ l _ => not_imp_comm.1 fun n => l (by simpa)

end SteinbergForms.Analysis
