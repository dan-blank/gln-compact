import GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Functions

noncomputable section
namespace SteinbergRankThree.Separation.Polynomials
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Finset

variable [Datum] {K : Lin} [Tensor K] {ι I : Type}

variable (K ι I) in
structure Product where
  jets : ι → Jets K
  side : I → ι
  sites : I → Set Site
  M : I → K.Map Unit Unit
  X : I → K.Sub Unit
  degree : I → ℝ
  nonneg (i) : 0 ≤ degree i
  apart_jets : Pairwise fun k l => Disjoint (jets k).sites (jets l).sites
  apart : Pairwise fun i j => Disjoint (sites i) (sites j)
  off (i k) : Disjoint (sites i) (jets k).sites
  on_M (i) : (On (sites i ∪ (jets (side i)).sites)).HasMap (M i)
  on_X (i) : On (sites i) (X i)
  poly (i) : (jets (side i)).IsPoly (degree i) (M i)

namespace Product
variable (P : Product K ι I) {J : Finset I} {i : I} {S : Set Site} {Z : K.Sub Unit} {w t : ℝ}

theorem isPoly (i k) : (P.jets k).IsPoly (P.degree i) (P.M i) := by
  obtain rfl | n := eq_or_ne (P.side i) k
  · exact P.poly i
  · exact (Jets.isPoly_const (On.compl (P.on_M i) ((P.off i k).union_left (P.apart_jets n)).symm)).mono (P.nonneg i)

theorem commute : Pairwise fun i j => Commute (P.M i) (P.M j) := fun i j n =>
  (P.poly i).commute (P.isPoly j _) (On.indepOver (P.on_M i) (P.on_M j) fun _ ⟨a, b⟩ =>
    a.resolve_left (Set.disjoint_right.1 ((P.apart n).union_right (P.off i _)) b))

def prod (J : Finset I) : K.Map Unit Unit := J.noncommProd P.M (P.commute.set_pairwise _)

def out (J : Finset I) (Z : K.Sub Unit) : K.Sub Unit := (P.prod J).image (J.inf P.X ⊓ Z)

@[simp] theorem out_empty : P.out ∅ Z = Z := by simp [out, prod]

variable [DecidableEq I]

variable [Fintype ι]

end Product
end SteinbergRankThree.Separation.Polynomials
