import Mathlib

namespace PadicSections.G

structure FreeP3Datum where
  Om : Type
  A : Type
  [fOm : Field Om]
  [fA : Field A]
  k0 : Subfield Om
  k : Subfield A
  k0_closed : ∀ x : Om, IsIntegral k0 x → x ∈ k0
  k0_infinite : Infinite k0
  k_closed : ∀ y : A, IsIntegral k y → y ∈ k
  io : k0 →+* k
  DD : Type
  [gDD : AddCommGroup DD]
  AddGroupTorsionFree : ∀ (n : ℕ) (d : DD), n ≠ 0 → n • d = 0 → d = 0
  ka : Omˣ →* Multiplicative DD
  br : Aˣ →* Multiplicative DD
  kernelCondition : ∀ y : Aˣ, br y = 1 ↔ (y : A) ∈ k
  GG : Set Om
  ElementSetNonempty : GG.Nonempty
  off_set_aux : ∀ u ∈ GG, u ∉ k0
  g : Om → A
  g_off : ∀ u ∈ GG, g u ∉ k

attribute [instance] FreeP3Datum.fOm FreeP3Datum.fA FreeP3Datum.gDD

end PadicSections.G
