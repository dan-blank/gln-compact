import Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
section mat
variable {k : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
def sieg (ι k : Type) [Field k] [Fintype ι] [DecidableEq ι] : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) k) where
  carrier := {g | g.toBlocks₂₁ = 0}
  mul_mem' {a b} ha hb := by
    show (a * b).toBlocks₂₁ = 0
    rw [← fromBlocks_toBlocks a, ← fromBlocks_toBlocks b, ha, hb, fromBlocks_multiply]; simp
  one_mem' := by ext i j; simp [toBlocks₂₁]
  add_mem' {a b} ha hb := by
    ext i j; have := congrFun₂ ha i j; have := congrFun₂ hb i j; simp_all [toBlocks₂₁]
  zero_mem' := by ext i j; simp [toBlocks₂₁]
  neg_mem' {a} ha := by ext i j; have := congrFun₂ ha i j; simp_all [toBlocks₂₁]
variable [CharZero k]
def hf (ι k : Type) [Field k] [DecidableEq ι] : Matrix ι ι k := (2 : k)⁻¹ • 1
end mat
end G1
end SymplecticTransfer
