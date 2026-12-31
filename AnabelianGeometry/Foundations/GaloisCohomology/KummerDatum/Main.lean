import Mathlib
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.FieldTheory.TwistedCharacterData.Statement

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K]

structure KummerDatumOverConstants (p l : ℕ) (D : HE.Datum K) (io : D.Om → HE.Cl K) where
  k0 : Subfield D.Om
  k0_eq : ∀ x : D.Om, x ∈ k0 ↔ x ∈ HE.algebraicConstants p D
  k : Subfield (HE.Cl K)
  k_eq : ∀ y : HE.Cl K, y ∈ k ↔ y ∈ HE.kSet (K := K) p
  k0_closed : ∀ x : D.Om, IsIntegral k0 x → x ∈ k0
  k0_infinite : Infinite k0
  k_closed : ∀ y : HE.Cl K, IsIntegral k y → y ∈ k
  io' : k0 →+* k
  io'_eq : ∀ c : k0, ((io' c : k) : HE.Cl K) = io c
  DD : Type
  [gDD : AddCommGroup DD]
  TorsionFree₂ : ∀ (n : ℕ) (d : DD), n ≠ 0 → n • d = 0 → d = 0
  ka : D.Omˣ →* Multiplicative DD
  br : (HE.Cl K)ˣ →* Multiplicative DD
  kernelCondition : ∀ y : (HE.Cl K)ˣ, br y = 1 ↔ (y : HE.Cl K) ∈ k
  kummerMap_const : ∀ x : D.Omˣ, (x : D.Om) ∈ HE.algebraicConstants p D → ka x = 1
  kummerClass_zero_iff : ∀ (m : ℕ) (x : D.Omˣ), (x : D.Om) ∈ D.Omm m →
    (HE.KummerClassVanishes p l D m x ↔ ka x = 1)
  sDD : HE.GK K → Multiplicative DD →* Multiplicative DD
  kummerMap_equivariant : ∀ (s : HE.GK K) (x : D.Omˣ),
    ka (Units.map (MulSemiringAction.toRingHom (HE.GK K) D.Om s).toMonoidHom x) = sDD s (ka x)
  compatibility₄ : ∀ (s : HE.GK K) (y : (HE.Cl K)ˣ),
    br (Units.map s.toAlgHom.toRingHom.toMonoidHom y) = sDD s (br y)

attribute [instance] KummerDatumOverConstants.gDD

end G
end PadicSections
