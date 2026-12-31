import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PoleBounds
import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.FrobeniusCoinvariants

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ)

abbrev CyclicWittTuple (f : ℕ) (P : Type) [Field P] : Type := ZMod f → WittFractionField p P

variable (f : ℕ) [NeZero f] (β : CyclicWittTuple p f P)

def ph (w : ℤ) (x : CyclicWittTuple p f P) : CyclicWittTuple p f P := fun i => β i ^ w * fb p (x (i - 1))

def TuplesWithEntriesIn (S : Set (WittFractionField p P)) : Set (CyclicWittTuple p f P) := {x | ∀ i, x i ∈ S}

def BaseLevelBoundedVectors : Set (WittFractionField p P) := GG p ι 1 0 0

def TT (v : ℚ) : Set (CyclicWittTuple p f P) := TuplesWithEntriesIn p f (RadiusValuationAtLeast p ι 0 v ∩ BaseLevelBoundedVectors p ι)

def b2 : WittFractionField p P := ((List.range f).map fun j => (⇑(fb p))^[j] (β (-(j : ZMod f)))).prod

def c0 (x : CyclicWittTuple p f P) : WittFractionField p P := ∑ j ∈ Finset.range f, (⇑(fb p))^[j] (x (-(j : ZMod f)))

def g0 (w : ℕ) (x : CyclicWittTuple p f P) : WittFractionField p P :=
  ∑ j ∈ Finset.range f, (p : WittFractionField p P)⁻¹ ^ (w * j) * (ph p f β w)^[j] x 0


structure CyclicFrameData where
  C : ℕ
  B : CyclicWittTuple p f P
  η : ZMod f → P
  e : P → Fin 4 → CyclicWittTuple p f P
  cl : P → WittFractionField p P

variable (Y : CyclicFrameData p f (P := P))

end Loc
end G
end PadicSections
