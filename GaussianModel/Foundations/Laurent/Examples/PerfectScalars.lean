import GaussianModel.Foundations.Laurent.Examples.Matrices
import GaussianModel.Foundations.Laurent.RichFields.UltrapowerClosureEnvelope

noncomputable section
namespace GaussianFoundations.Laurent.Example
open Function Set Polynomial
variable {F F' ι : Type} [OpField F] [OpField F'] [Countable ι] {φ : F →ₒ F'} {p : ℕ}

variable (F p) in
structure Perfect : Prop where
  [perfect : PerfectField (Scalar F)]
  [char : CharP (Scalar F) p]

theorem Perfect.of_integral (i : φ.scalar.IsIntegral) : Perfect F p → Perfect F' p := fun {..} => by
  algebraize [φ.scalar]
  exact { perfect := Algebra.IsAlgebraic.perfectField (K := Scalar F), char := (φ.scalar.charP_iff_charP p).1 ‹_› }

theorem Perfect.closure : Perfect F p → Perfect (AlgClosure F) p := .of_integral (scalar_integral (AlgClosure.galois F).isGalois)

theorem Perfect.op : Perfect F p → Perfect (Op (lin F)) p :=
  .of_integral ((toOp F).scalar.isIntegral_of_surjective fun s => ⟨(ofOp F).scalar s, Subtype.ext (toOp_ofOp _)⟩)

end GaussianFoundations.Laurent.Example
