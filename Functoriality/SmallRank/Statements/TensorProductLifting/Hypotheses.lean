import Functoriality.SmallRank.Statements.TensorProductLifting.Defs

open scoped NumberField Pointwise Matrix TensorProduct
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World GaloisComparison

namespace TensorProductLifting
structure Ext {m : ℕ} (W : World m) where
  V : World (m * m)
  wl : W.Cusp → (Fin m → ℤ) → Prop
  hw : ∀ (l : ℕ) [Fact l.Prime], Ideal Zb → (G → (Ol l)ˣ) → G → ℤ
  autE : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Fld → Fld → Rep m (Ol l) → Prop

variable {m : ℕ} (W : World m) (X : Ext W)

end TensorProductLifting
