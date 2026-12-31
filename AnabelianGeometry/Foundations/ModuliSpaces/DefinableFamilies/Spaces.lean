import Mathlib
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FixedPointSeriesCongruence
open HR Function Classical

structure AmbientData where
  I : Type
  Pl : I → Type
  St : I → Type
  pw : ∀ {i}, St i → ℕ → St i
  ac : ∀ {i}, St i → Equiv.Perm (Pl i)
  Ty : Type 1
  lev : Ty → ℕ
  sz : Ty → ℕ
  A : Ty → Type
  inn : ∀ τ, Set (A τ)
  Fm : Ty → I → Type
  sm : ∀ {τ i}, A τ → Fm τ i → Fm τ i
  pt : ∀ {τ i}, Fm τ i → Fin (sz τ) → Pl i
  mv : ∀ {τ i}, St i → Fm τ i → Fm τ i
structure Sp (Α : AmbientData) where
  Y : Α.I → Type
  supp : ∀ {i}, Y i → Set (Α.Pl i)
  fr : ∀ {i}, Α.St i → Equiv.Perm (Y i)
  E : Α.Ty → Type
  cd : ∀ {τ i}, Α.Fm τ i → Y i → E τ
variable {Α : AmbientData} (S T : Sp Α)
def Sp.pl (Α : AmbientData) (n : ℕ) : Sp Α := ⟨fun i => Fin n ⊕ Α.Pl i, Sum.elim (fun _ => ∅) fun x => {x}, fun ξ => Equiv.sumCongr 1 (Α.ac ξ),
  fun τ => Fin n ⊕ Set (Fin (Α.sz τ)), fun m => Sum.map id fun x => Α.pt m ⁻¹' {x}⟩
def Sp.pi (M : ℕ) : Sp Α := ⟨fun i => Fin M → S.Y i, fun y => ⋃ a, S.supp (y a), fun ξ => Equiv.piCongrRight fun _ => S.fr ξ,
  fun τ => Fin M → S.E τ, fun m y a => S.cd m (y a)⟩
end FixedPointSeriesCongruence
end G
end PadicSections
