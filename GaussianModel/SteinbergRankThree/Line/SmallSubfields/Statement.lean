import GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs
import GaussianModel.SteinbergRankThree.Line.Defs
import GaussianModel.SteinbergRankThree.Adic.DeepReduction

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Adic Half Filter

variable {L L' K : Lin} [World L] [World L'] [Tensor K] {Z : GaussianFoundations.Flow} {Θ : Integers.Theta L} {N : Cover Θ Z} {𝒯 : Ultrafilter ℕ} {e : ℕ → ℕ+}
  {F : Type} [Field F] [NumberField F] {v : Ideles.Place F}

def Stretches (N : Cover Θ Z) (Λ : ModelUltralimit 𝒯 (fun _ => L) (fun t => e t) L') (ψ : PartialFieldEmb N.field L') : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, N.field X → Λ.To (fun t => N.act (Z.real (Real.log (e t))) X) (ψ X)

end SteinbergRankThree
