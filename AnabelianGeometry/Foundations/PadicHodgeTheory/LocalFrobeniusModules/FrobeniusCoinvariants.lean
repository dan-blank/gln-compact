import AnabelianGeometry.Foundations.PadicHodgeTheory.LocalFrobeniusModules.PerfectValuedField

noncomputable section

namespace PadicSections
namespace G
namespace Loc

variable (p : ℕ) [Fact p.Prime] {κ P : Type} [Field κ] [Field P] [CharP P p] [PerfectRing P p]
  (ι : P →+* HahnSeries ℚ κ) {κ' P' : Type} [Field κ'] [Field P'] [CharP P' p] [PerfectRing P' p]
  (ι' : P' →+* HahnSeries ℚ κ') (f : ℕ)

def CongruentModFrobeniusCoboundary (N : ℤ) (x y : WittFractionField p P) : Prop := ∃ r, x - y - ((⇑(fb p))^[f] r - r) ∈ WittDigitsVanishBelow p N

def Ce (x y : WittFractionField p P) : Prop := ∀ N, CongruentModFrobeniusCoboundary p f N x y

def ScalesValuation (e : ℚ) (g : P →+* P') : Prop :=
  0 < e ∧ ∀ (x : P) (c : ℚ), (c : WithTop ℚ) ≤ vv ι x ↔ ((e * c : ℚ) : WithTop ℚ) ≤ vv ι' (g x)

end Loc
end G
end PadicSections
