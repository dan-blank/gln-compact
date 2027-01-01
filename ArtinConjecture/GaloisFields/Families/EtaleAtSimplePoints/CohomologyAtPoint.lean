import ArtinConjecture.GaloisFields.Families.EtaleAtSimplePoints.FieldExtensionCoordinates
set_option autoImplicit false
namespace ArtinGaloisProofs.f6_63v
open Matrix

structure Dat (L : Type) [Field L] (T H : Type) (rk : ℕ → ℕ) where
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) L
  op : T → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L
  ev : T → L
  hY : H → ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) L

variable {L L' : Type} [Field L] [Field L'] {T H : Type} {rk : ℕ → ℕ}

namespace Dat
variable (D : Dat L T H rk)
def B : ∀ i, Submodule L (Fin (rk i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (D.d i).mulVecLin
def Z (i : ℕ) : Submodule L (Fin (rk i) → L) := LinearMap.ker (D.d i).mulVecLin
def map (ι : L →+* L') : Dat L' T H rk where
  d i := (D.d i).map ι
  op t i := (D.op t i).map ι
  ev t := ι (D.ev t)
  hY h i := (D.hY h i).map ι
def Pres (i : ℕ) : Prop := ∀ t (x : Fin (rk i) → L), x ∈ D.B i → (D.op t i - D.ev t • (1 : Matrix _ _ L)) *ᵥ x ∈ D.B i
end Dat

variable {ι : L →+* L'} (C : FieldExtensionCoordinates ι) (D : Dat L T H rk)

end ArtinGaloisProofs.f6_63v
