import Mathlib
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

namespace PadicSections
namespace G

open Classical

variable (F Om Pl : Type) (R : Pl → Type) [Field F] [Fintype F] [Field Om]
  [∀ y, Field (R y)] [∀ y, Fintype (R y)] [∀ y, Algebra F (R y)]

abbrev DivisorUnitIdele : Type := Multiplicative (Pl →₀ ℤ) × ((y : Pl) → (R y)ˣ)

structure IdeleCharacterData where
  ps : AddChar F Om
  ps_ne : ps ≠ 1
  finDeg : ∀ n : ℕ, {y : Pl | Module.finrank F (R y) = n}.Finite
  CC : Subgroup (DivisorUnitIdele Pl R →* Omˣ)
  g : ℕ
  P : Polynomial ℤ
  s : ℕ

variable {F Om Pl R}

noncomputable def ideleCharLocalComponent (ch : DivisorUnitIdele Pl R →* Omˣ) (y : Pl) : (R y)ˣ →* Omˣ :=
  ch.comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun y => (R y)ˣ) y))

end G
end PadicSections
