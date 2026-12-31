import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import ForMathlib.Lie.RootSystem.Defs

noncomputable section

namespace Science.SplitGroups

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

variable {P} in
theorem aut_coweightMap_root (g : P.flip.Aut) (a : ι) : g.coweightMap (P.root (g • a)) = P.root a :=
  (RootPairing.Hom.coroot_coweightMap_apply _ _ _ g.toHom).trans
    (congrArg P.root (g.indexEquiv.symm_apply_apply a))

variable {P} in
theorem aut_pairing_smul (g : P.flip.Aut) (χ : X) (y : Y) :
    P.toLinearMap χ (g • y) = P.toLinearMap (g.coweightMap χ) y :=
  LinearMap.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply _ _ χ g.toHom) y

variable {P} (b : P.Base)

export RootSystem (posRoots mem_posRoots)

section
variable [Fintype ι] {G : Type*} [Group G] [MulAction G ι]

open scoped Classical in
def inversions (w : G) : Finset ι := (posRoots b).filter fun a => ¬b.IsPos (w⁻¹ • a)

variable {b}

@[simp] theorem mem_inversions {w : G} {a : ι} : a ∈ inversions b w ↔ b.IsPos a ∧ ¬b.IsPos (w⁻¹ • a) := by
  simp [inversions]

@[simp] theorem inversions_one : inversions b (1 : G) = ∅ := by
  ext a; simp

end

end Science.SplitGroups
