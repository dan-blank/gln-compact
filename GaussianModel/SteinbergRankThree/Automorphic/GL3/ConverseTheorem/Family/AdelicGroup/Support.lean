import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup.Iwasawa

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic NumberField IsDedekindDomain Filter Topology
open scoped Pointwise Matrix

variable {k : Type} [Field k] [NumberField k] {n r s m : ℕ}
  {a b g u κ : G k n} {S S' : Set (Option (Place k))} {v : Place k} {ψ : AddChar (Adele k) Circle}

open Grp

variable {y y' : ℝ} {H : Subgroup (G k n)} {E : Type} [AddCommMonoid E] [TopologicalSpace E]

instance : Countable (Cosets H) :=
  have : Countable ↥(global k n ⊓ H) := (Subgroup.inclusion_injective inf_le_left).countable
  Quotient.countable

theorem cosets_eq {a b : ↥(global k n ⊓ H)} : (⟦a⟧ : Cosets H) = ⟦b⟧ ↔ b.1 * a.1⁻¹ ∈ Uni k n :=
  Quotient.eq.trans QuotientGroup.rightRel_apply

end AutomorphicGLn.Family
