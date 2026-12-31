import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace TruncatedWittModel

abbrev PowerQuotientRing (W : Type) [CommRing W] (p : W) (κ : ℕ) : Type := W ⧸ Ideal.span {p ^ κ}

def StabOn {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (T : Module.End R M)
    (L : Submodule R M) : Submodule R M :=
  ⨅ m : ℕ, L.map (T ^ m)

structure Model (W : Type) [CommRing W] (p : W) (Sg : Type) where
  A : ℕ → Type
  [addCommGroup₂ : ∀ κ, AddCommGroup (A κ)]
  [md : ∀ κ, Module (PowerQuotientRing W p κ) (A κ)]
  T : Sg → ∀ κ, Module.End (PowerQuotientRing W p κ) (A κ)
  L : ∀ κ, Submodule (PowerQuotientRing W p κ) (A κ)
  ps : ∀ κ, A (κ + 1) →+ A κ

attribute [instance] Model.addCommGroup₂ Model.md

variable {W : Type} [CommRing W] {p : W} {Sg : Type}

def Model.ModelWordOperator (X : Model W p Sg) (κ : ℕ) (u : List Sg) : Module.End (PowerQuotientRing W p κ) (X.A κ) :=
  u.foldl (fun B d => X.T d κ * B) 1

def red (W : Type) [CommRing W] (p : W) (κ : ℕ) : PowerQuotientRing W p (κ + 1) →+* PowerQuotientRing W p κ :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow p (Nat.le_succ κ)))

end TruncatedWittModel
end G
end PadicSections
