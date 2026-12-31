import GaussianModel.MaassForms.TwoLegs.Reciprocity.Fibres.Genericity
import GaussianModel.MaassForms.TwoLegs.FixedLeg.FibreRestriction

noncomputable section
namespace Maass.Legs.ReciprocityClassField.Fibres
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Rules Frozen
open GaussianFoundations.Fibres (corank sec)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {ι : Type} [Finite ι] {S X : L.Sub ι} {δ ε : ℝ}

variable (Z) in
def cell (n : ℕ) : Z → ℝ := (Rules.exists_thin (Z := Z) (Nat.one_div_pos_of_nat (n := n))).choose

structure Part (c : GaussianFoundations.Curve L Z) (P : Class L) where
  y : c.Point
  fine : y.Fine
  dom : P ≤ y.Dom
  generic ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄ : P X → c.C Y → Tendsto (fun u => exc (y (c.tr u X)) Y) (Frozen.far Z) (𝓝 (exc X Y))

variable (c) in
abbrev field : SubField L := ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩

variable (c) in
def shift (u : Z) : PartialFieldEmb (field c) L := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩

end Maass.Legs.ReciprocityClassField.Fibres
