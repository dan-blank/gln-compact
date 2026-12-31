import GaussianModel.SteinbergRankThree.Adic.OrdinaryOperator
import GaussianModel.SteinbergRankThree.Adic.Lattice.ColumnModules

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix

class Blocks {σ : Scale} (ι n : σ → Type) (α : outParam Type) where
  equiv (i) : α × ι i ≃ n i

section
variable {σ : Scale} {ι m n : σ → Type} {α β : Type}

instance Blocks.self : Blocks ι ι Unit := ⟨fun _ => .punitProd _⟩

instance Blocks.prod : Blocks ι (fun i => α × ι i) α := ⟨fun _ => .refl _⟩

instance Blocks.sum [a : Blocks ι m α] [b : Blocks ι n β] : Blocks ι (fun i => m i ⊕ n i) (α ⊕ β) :=
  ⟨fun i => (Equiv.sumProdDistrib ..).trans ((a.equiv i).sumCongr (b.equiv i))⟩

end

variable [Datum]

variable {𝕜 : Coef} {σ : Scale} {ι m n : σ → Type} {α β : Type} [Fintype α] [Fintype β] {K : Lin} [Tensor K] [ValuedField K]

def Bop.toMap (a : Matrix α β (Bop K)) : K.Map β α :=
  (Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.matrix fun x y => Bop.val (a x y)).comp (.ofMat (.pull Prod.fst)))

variable (K) [AdicField σ K] (R : Chart ι) [A : Blocks ι m α] [B : Blocks ι n β]

def ordBlocks (a : ∀ i, Matrix (m i) (n i) Cl) : Matrix α β (Bop K) :=
  .of fun x y => ordOp K R fun i => (a i).submatrix (fun u => A.equiv i (x, u)) fun v => B.equiv i (y, v)

def blockMap (a : ∀ i, Matrix (m i) (n i) Cl) : K.Map β α := Bop.toMap (ordBlocks K R a)

end SteinbergRankThree
