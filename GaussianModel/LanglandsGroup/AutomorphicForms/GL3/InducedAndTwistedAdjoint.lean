import GaussianModel.LanglandsGroup.AutomorphicForms.RepresentationOperations
import GaussianModel.Foundations.Motives.Arithmetic.RegularRepresentation
import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import GaussianModel.Foundations.Motives.Reductions.Tower

namespace LanglandsGroupTheory.RankThree
open GaussianFoundations GaussianFoundations.Integers Filter LanglandsGroupTheory.Statement
open GaussianFoundations.Ideles (Place pnorm)
open Maass.Legs (primesAbove eventually_primesAbove)

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {d : ℕ} {γ : ℕ → Multiset ℂ}

theorem roots_of_traces {A : Matrix (Fin d) (Fin d) ℂ} {t : Multiset ℂ} (h : ∀ j : ℕ, (A ^ j).trace = (t.map (· ^ j)).sum) : A.charpoly.roots = t :=
  Motives.Arithmetic.eq_of_power_sums fun j => (Motives.Induction.trace_pow A j).symm.trans (h j)

end LanglandsGroupTheory.RankThree
