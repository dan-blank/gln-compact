import GaussianModel.Foundations.Nullstellensatz.Gates.Traces
import GaussianModel.Foundations.Nullstellensatz.Flat.Main
import GaussianModel.Foundations.Existence.Constants.Field
import GaussianModel.Foundations.Existence.RationalFamilies.Embeddings

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Gates
open Equiv Galois Existence Existence.Model

variable {R N N' : Type} [Field R] [Hermitian N] [Hermitian N'] {S T : Set Site} {a b : Big R} {P P' H : Subgroup (Big R)} {φ φ' : Big R → ℂ}
  {u : Big R → N} {u' : Big R → N'} {g : Perm Site}

variable [Constants N] [Constants N']

variable (R) in
def sign (p : Pt) : Big R := (1, negate p, -1)

end GaussianFoundations.Nullstellensatz.Gates
