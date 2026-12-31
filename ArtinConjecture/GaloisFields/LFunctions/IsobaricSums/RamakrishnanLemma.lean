import Functoriality.SmallRank.Statements.CuspForms.Statement
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.VirtualIsobaricSum
open Filter IsDedekindDomain NumberField
open scoped Classical

structure VirtualIsobaricSum₂ (F : Type) [Field F] [NumberField F] (k : ℕ) where
  rk : Fin k → ℕ
  φ : (i : Fin k) → RamanujanSelberg.G F (rk i) → ℂ
  n : Fin k → ℤ
  y : Fin k → ℝ
  sat : Fin k → RamanujanSelberg.Pl F → Multiset ℂ

variable {F : Type} [Field F] [NumberField F] {k : ℕ}

def VirtualIsobaricSum₂.a (D : VirtualIsobaricSum₂ F k) (v : RamanujanSelberg.Pl F) (r : ℕ) : ℂ :=
  ∑ i, (D.n i : ℂ) * ((RamanujanSelberg.q v ^ ((r : ℝ) * D.y i) : ℝ) : ℂ) * ((D.sat i v).map (· ^ r)).sum

end ArtinGalois.VirtualIsobaricSum
