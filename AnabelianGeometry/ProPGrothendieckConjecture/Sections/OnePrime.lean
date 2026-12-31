import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupStatement
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

namespace ProPGrothendieck
theorem surfaceGroup_singleton_iff_isProPSurfaceGroup {p g : ℕ} [h : Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {a b : Fin g → Q} : SfS {p} a b ↔ IsProPSurfaceGroup p a b :=
  and_congr_right' (and_congr_right' (forall₃_congr fun _ _ _ => imp_congr_left ⟨fun o => .of_card (Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' (o _)),
    fun o _ u v => let ⟨_, e⟩ := IsPGroup.iff_card.1 o; (Nat.prime_dvd_prime_iff_eq u h.1).1 (u.dvd_of_dvd_pow (e ▸ v))⟩))
end ProPGrothendieck
