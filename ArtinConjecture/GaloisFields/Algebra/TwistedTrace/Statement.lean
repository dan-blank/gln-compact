import Mathlib
import ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGalois.FA

section TT
variable (O : Type) [CommRing O] (m f : ℕ) [NeZero f]

abbrev B0 := MvPowerSeries (Fin m × ZMod f) O
def cyclicVariableShift : B0 O m f ≃ₐ[O] B0 O m f :=
  MvPowerSeries.renameEquiv O (Equiv.prodCongr (Equiv.refl (Fin m)) (Equiv.addRight (1 : ZMod f)))
def diag : B0 O m f →ₐ[O] MvPowerSeries (Fin m) O := MvPowerSeries.rename (Prod.fst)
abbrev BB (q : Ideal (B0 O m f)) [q.IsPrime] :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime q)) (Localization.AtPrime q)
def toB (q : Ideal (B0 O m f)) [q.IsPrime] : B0 O m f →+* BB O m f q :=
  (algebraMap (Localization.AtPrime q) (BB O m f q)).comp (algebraMap _ (Localization.AtPrime q))
def LocalizedDiagonalIdeal₂ (q : Ideal (B0 O m f)) [q.IsPrime] : Ideal (BB O m f q) :=
  (RingHom.ker (diag O m f)).map (toB O m f q)
abbrev LocalizedBaseQuotient (q : Ideal (B0 O m f)) [q.IsPrime] := BB O m f q ⧸ LocalizedDiagonalIdeal₂ O m f q
end TT

open Filter Topology

def valAt (p : ℕ) {Λ : Type} [CommRing Λ] (Q : Ideal Λ) [Q.IsPrime] (x : Λ) : ℝ :=
  ((Ring.ord (Localization.AtPrime Q) (algebraMap Λ _ x)).toNat : ℝ) /
    ((Ring.ord (Localization.AtPrime Q) (p : Localization.AtPrime Q)).toNat : ℝ)

def PointsOverMixedCharacteristicDVR : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [IsAdicComplete (IsLocalRing.maximalIdeal W) W], (p : W) ∈ IsLocalRing.maximalIdeal W →
  ∀ (C : Type) [Field C] [IsAlgClosed C] [Algebra W C] (v : Valuation C NNReal),
    v (p : C) = (p : NNReal)⁻¹ → (∀ w : W, v (algebraMap W C w) ≤ 1) →
  ∀ (e : ℕ) (Λ : Type) [CommRing Λ] [IsDomain Λ] [IsIntegrallyClosed Λ]
    [Algebra (MvPowerSeries (Fin e) W) Λ] [Module.Finite (MvPowerSeries (Fin e) W) Λ]
    [FaithfulSMul (MvPowerSeries (Fin e) W) Λ]
    (Q : Ideal Λ) [Q.IsPrime], Q.height = 1 → (p : Λ) ∈ Q →
  ∃ x : ℕ → (Λ →+* C),
    (∀ j (w : W), x j (algebraMap _ Λ (MvPowerSeries.C w : MvPowerSeries (Fin e) W)) = algebraMap W C w) ∧
    (∀ j i, IsOfFinOrder (1 + x j (algebraMap _ Λ (MvPowerSeries.X i : MvPowerSeries (Fin e) W)))) ∧
    (∀ j i, v (x j (algebraMap _ Λ (MvPowerSeries.X i : MvPowerSeries (Fin e) W))) < 1) ∧
    ∀ g : Λ, g ≠ 0 → Tendsto (fun j => ((v (x j g) : NNReal) : ℝ)) atTop (𝓝 ((p : ℝ) ^ (-valAt p Q g)))

section step1
variable {R : Type} [CommRing R] {a b e : ℕ}
def IsMid (d0 : Matrix (Fin b) (Fin a) R) (d1 : Matrix (Fin e) (Fin b) R) (u : Matrix (Fin b) (Fin b) R) : Prop :=
  (∃ u0, u * d0 = d0 * u0) ∧ ∃ u2, d1 * u = u2 * d1
end step1
open scoped TensorProduct in
def UnramifiedExtensionNormality : Prop := ∀ (O W : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W] (f : O →+* W),
  (IsLocalRing.maximalIdeal O).map f = IsLocalRing.maximalIdeal W →
  ∀ (d : ℕ) (T : Type) [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [IsLocalRing T]
    [Algebra (MvPowerSeries (Fin d) O) T] [Module.Finite (MvPowerSeries (Fin d) O) T]
    [FaithfulSMul (MvPowerSeries (Fin d) O) T],
    (∀ t : T, ∃ o : O, ¬ IsUnit (t - algebraMap (MvPowerSeries (Fin d) O) T (MvPowerSeries.C o))) →
    letI : Algebra (MvPowerSeries (Fin d) O) (MvPowerSeries (Fin d) W) := (MvPowerSeries.map f).toAlgebra
    IsDomain (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) ∧
    IsIntegrallyClosed (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W) ∧
    IsLocalRing (T ⊗[MvPowerSeries (Fin d) O] MvPowerSeries (Fin d) W)

def F_degree : Prop := ∀ (S A' A L : Type) [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
  [CommRing A'] [IsDomain A'] [CommRing A] [IsDomain A] [Algebra S A'] [Algebra S A] [Module.Finite S A']
  [Module.Finite S A] [FaithfulSMul S A'] [FaithfulSMul S A] [Field L] [IsAlgClosed L] (f : A' →ₐ[S] A) (x : S →+* L),
  Function.Injective f →
  (∀ (Q : Ideal A) [Q.IsPrime], Q.comap (algebraMap S A) = RingHom.ker x → Algebra.IsEtaleAt S Q) →
  (∀ y y' : A →+* L, y.comp (algebraMap S A) = x → y'.comp (algebraMap S A) = x →
    y.comp f.toRingHom = y'.comp f.toRingHom → y = y') →
  ∀ a : A, ∃ u v : A', f v ≠ 0 ∧ f v * a = f u

def CharpolyRootsAtPoint : Prop := ∀ (B Z L : Type) [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [IsNoetherianRing B]
  [CommRing Z] [IsDomain Z] [Algebra B Z] [Module.Finite B Z] [FaithfulSMul B Z] [Field L] [IsAlgClosed L]
  (t : Z) (x : B →+* L),
  let P : Polynomial B := minpoly B t ^ (Module.finrank B Z / (minpoly B t).natDegree)
  (∀ r, (P.map x).IsRoot r ↔ ∃ y : Z →+* L, y.comp (algebraMap B Z) = x ∧ y t = r) ∧
  ∀ y : Z →+* L, y.comp (algebraMap B Z) = x →
    (∀ y' : Z →+* L, y'.comp (algebraMap B Z) = x → y' t = y t → y' = y) →
    (∀ (Q : Ideal Z) [Q.IsPrime], Q = RingHom.ker y → Algebra.IsEtaleAt B Q) →
    (P.map x).rootMultiplicity (y t) = 1

end ArtinGalois.FA
