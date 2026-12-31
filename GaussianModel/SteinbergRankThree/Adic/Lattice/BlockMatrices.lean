import GaussianModel.SteinbergRankThree.Adic.Lattice.Defs
import GaussianModel.SteinbergRankThree.Adic.SupportDisjointness

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix

variable [Datum] {σ : Scale} {ι l m n : σ → Type} {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] {K : Lin} [Tensor K] [ValuedField K]

namespace Bop
variable (a b : Matrix α β (Bop K))

theorem toMap_apply (x u) : toMap a x u = ∑ v, val (a u v) (fun _ => x v) () := by simp [toMap]

theorem onMap_toMap_apply {L} (φ : Hom K L) (x u) : φ.onMap (toMap a) x u = ∑ v, φ.onMap (val (a u v)) (fun _ => x v) () := by simp [toMap]

@[simp] theorem toMap_unit (a : Matrix Unit Unit (Bop K)) : toMap a = val (a () ()) := by ext; simp [toMap_apply]

theorem perm_toMap (g) : (perm g).onMap (toMap a) = toMap (a.map (g • ·)) := by ext; simp [toMap_apply, onMap_toMap_apply]

end Bop

variable [AdicField σ K] (R : Chart ι) [A : Blocks ι m α] [B : Blocks ι n β] [C : Blocks ι l γ] {a b : ∀ i, Matrix (m i) (n i) Cl}

@[simp] theorem blockMap_self (a : ∀ i, Matrix (ι i) (ι i) Cl) : blockMap K R a = ordMap K R a := Bop.toMap_unit _

@[simp] theorem perm_blockMap (g) (a : ∀ i, Matrix (m i) (n i) Cl) : (perm g).onMap (blockMap K R a) = blockMap K (R.move g) a :=
  (Bop.perm_toMap ..).trans (congrArg _ (Matrix.ext fun _ _ => perm_ordOp ..))

end SteinbergRankThree
