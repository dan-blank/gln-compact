import GaussianModel.SteinbergRankThree.Line.Theta.ExactValues

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter Topology Finset NumberField.mixedEmbedding
open GaussianFoundations.Ideles (Idele Adele arch site primeIdele primeClass atFin)
open Maass.Legs.Theta (red)
open Away (adele)
open scoped Classical Pointwise

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {𝔩 : Ideles.Place F} {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ}
  (𝓦 : Wide τ F L) (hat : Point (FieldUltrapower 𝒱 L) k) (emb : PartialFieldEmb (Integers.constants L) k) (C : Curve k (Shift 𝔩) (Away 𝔩))

structure Setting extends Design 𝔩 𝓦 where
  le : (𝒱 : Filter ℕ) ≤ atTop
  bridge : SteinbergRankThree.Legs.Bridge (FieldUltraproduct.ultra 𝒱 _) hat 𝓦.toMatrices C
  const (X : L.Sub Unit) : hat (ulim 𝒱 fun _ => X) = emb X

variable {𝓦 hat emb C}

namespace Setting
open Design
variable (S : Setting 𝓦 hat emb C) {v w : Away 𝔩} {s ε : ℝ}

def Θ (v : Away 𝔩) (c : Cl F) (s : ℝ) : k.Sub Unit := red hat fun m => S.V v (c * primeClass 𝔩 ^ m) s

variable [Boxes]

end Setting
end SteinbergRankThree.Line.Theta
