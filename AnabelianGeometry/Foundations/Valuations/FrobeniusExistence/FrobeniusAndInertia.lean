import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.GaloisRepresentations.CharacterExistence.FrobeniusOnConstants

noncomputable section

namespace PadicSections
namespace G

open HE

section FrL
variable {K : Type} [Field K] {p : ℕ} {s : ValuationSubring (Cl K)}

theorem inertAt_fixes_constants (hp : p.Prime) [CharP (Cl K) p] {w : GK K} (hw : InertAt w s) {c : Cl K}
    (hc : c ∈ kSet (K := K) p) : w c = c := by
  have hd : w c - c ∈ kSet (K := K) p := FrobeniusOnRoots.sub_mem hp (FrobeniusOnRoots.gal_mem w hc) hc
  have hv := hw.2 c (FrobeniusOnRoots.mem_u hp s hc)
  by_contra hne
  have hne' : w c - c ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨m, hm, hdm⟩ := hd
  have hq := FrobeniusOnRoots.two_le hp hm
  have h1 := FiniteConstantPowers.unit_of hq hdm hne'
  rw [FrobeniusOnRoots.val_root s (by omega) h1] at hv
  exact lt_irrefl _ hv

end FrL

end G
end PadicSections

end
