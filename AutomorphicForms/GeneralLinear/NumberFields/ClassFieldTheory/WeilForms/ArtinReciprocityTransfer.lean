import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Transfer
import AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.CharacterSeparation
import AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.LocalBaseChange
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.DecompositionGroups

open NumberField Filter RamanujanSelberg Topology Function
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted Pre GeneralLinearForms.Main.Top

namespace ArtinTransfer
variable {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] {M : Model} {F : Pre} {θ : M.Z →ₜ* F.W} {p : Nat.Primes}

def emb (p : Nat.Primes) (x : M.Z) : Qbar →+* PadicAlgCl p := (M.e p).comp (M.gal x : Qbar →+* Qbar)

theorem J_le [IsGalois K N] (i : N →+* Qbar) (c : ∀ σ τ : Gal(N/K), σ * τ = τ * σ) : F.J (i.comp (algebraMap K N)) ≤ F.H i :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.2 fun a ha b hb => by
    obtain ⟨σ, s⟩ := exists_over ha
    obtain ⟨τ, t⟩ := exists_over hb
    have := ((s.mul t).mul s.inv).mul t.inv
    rw [c σ, mul_inv_cancel_right, mul_inv_cancel] at this
    exact over_one.1 this) isClosed_H

end ArtinTransfer
open ArtinTransfer

end GeneralLinearForms.WeilForms
