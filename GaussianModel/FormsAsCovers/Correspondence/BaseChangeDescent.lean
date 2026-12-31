import GaussianModel.FormsAsCovers.Correspondence.Irreducible
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.Main
import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers
import GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.CubicInduction
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.AutomorphicInduction

namespace FormsAsCovers.Close
open Filter LanglandsGroupTheory AutomorphicGLn.Statement AutomorphicGLn.Converse.Rational SteinbergRankThree.Full.Cases
open GaussianFoundations (Lin World)
open Maass.Legs (primesAbove eventually_primesAbove)
variable {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {k : Type} [Field k] [NumberField k] {Q : RationalCuspForms} {F : AllForms}

theorem placesOver_eq (p : Nat.Primes) : AutomorphicGLn.Input.placesOver k p = primesAbove k p := Finset.ext fun v => AutomorphicGLn.Input.mem_placesOver.trans
  ⟨fun e => Maass.Legs.mem_primesAbove_of_pow (e ▸ AutomorphicGLn.Converse.placeNorm_eq_pow v),
    fun m => (congrArg Nat.minFac (pnorm_eq_pow m)).trans (p.2.pow_minFac (primeDegree_pos v).ne')⟩

variable (h : Equipped L) (K : AllSatisfyClassicalTheorems Q F) (π : Q.Form)
include h K

end FormsAsCovers.Close
