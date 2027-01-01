import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionDuality.EigensectionPairing

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.EigensectionDuality₂ PowerSeries Matrix
noncomputable section

section Ring
variable {S : Type} [CommRing S] {g n : ℕ}

def isCuspChain (k : ProPSurfaceGroupDuality.Gen g n → S) : Prop := (∀ i, k (ProPSurfaceGroupDuality.ga i) = 0) ∧ ∀ i, k (ProPSurfaceGroupDuality.gb i) = 0

theorem bf_eq_zero_of_cusp_chain_left (hC : ProPSurfaceGroupDuality.CompactSupportCohomologyCone) (u : ProPSurfaceGroupDuality.Gen g n → Sˣ) (hrel : ProPSurfaceGroupDuality.surfaceRelator₄ u = 1)
    (hc : ∀ c, u (ProPSurfaceGroupDuality.gx c) = 1) {k : ProPSurfaceGroupDuality.Gen g n → S} (hk : isCuspChain k) (h' : ProPSurfaceGroupDuality.Gen g n → S) :
    ProPSurfaceGroupDuality.bf u k h' = 0 := by
  have h1 := ((hC S g n u hrel).2.2.2.2.2.2 k 0).mpr (by
    rw [zero_smul, sub_zero]
    exact ⟨hk.1, hk.2, fun c => by rw [ProPSurfaceGroupDuality.bd, hc, Units.val_one, sub_self, zero_mul]⟩)
  rw [ProPSurfaceGroupDuality.bf, h1, zero_smul, dotProduct_zero]

end Ring

variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {g n R : ℕ}
  {A : ProPSurfaceGroupDuality.Gen g n → Fin R → PowerSeries CC}

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Du
