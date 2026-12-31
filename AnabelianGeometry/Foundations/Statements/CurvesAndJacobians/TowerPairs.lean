import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian
import AnabelianGeometry.Foundations.Statements.NonIsotrivialCurves.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

structure T2 (K k : Type) [Field K] [Field k] [Algebra K k] where
  T : Type
  T' : Type
  [fT : Field T]
  [fT' : Field T']
  [iT : Algebra k T]
  [iT' : Algebra k T']
  Pg : Type
  [gP : Group Pg]
  d : Pg →* (k ≃ₐ[K] k)
  ρ : Pg →* RingAut T
  ρ' : Pg →* RingAut T'

attribute [instance] T2.fT T2.fT' T2.iT T2.iT' T2.gP

section S

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def Fxd (ρ : G →* RingAut X) (N : Subgroup G) : Set X := {x | ∀ g ∈ N, ρ g x = x}

def Sab (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) (J : Set X) : Subgroup G :=
  d.ker ⊓ ⨅ x ∈ J, (MulAction.stabilizer (RingAut X) x).comap ρ

variable (k) in
def fx (ρ : G →* RingAut X) (N : Subgroup G) : IntermediateField k X :=
  IntermediateField.adjoin k (Fxd ρ N)

def IsUnramifiedCurveTower (l : ℕ) (d : G →* (k ≃ₐ[K] k)) (ρ : G →* RingAut X) : Prop :=
  (∀ (g : G) (c : k), ρ g (algebraMap k X c) = algebraMap k X (d g c)) ∧
  ∀ J : Finset X,
    B.IsFunField k (fx k ρ (Sab d ρ (J : Set X))) ∧
    (∃ a : ℕ, (Sab d ρ (J : Set X)).relIndex d.ker = l ^ a) ∧
    (∀ (hle : fx k ρ (Sab d ρ ∅) ≤ fx k ρ (Sab d ρ (J : Set X)))
      (W : B.HPlace k (fx k ρ (Sab d ρ (J : Set X)))) (V : B.HPlace k (fx k ρ (Sab d ρ ∅)))
      (t : fx k ρ (Sab d ρ ∅)),
      W.1.comap (IntermediateField.inclusion hle).toRingHom = V.1 → B.IsUnif V t →
        B.IsUnif W (IntermediateField.inclusion hle t)) ∧
    (∀ (f : fx k ρ (Sab d ρ (J : Set X))) (D : B.HDiv k (fx k ρ (Sab d ρ (J : Set X)))),
      f ≠ 0 → B.IsDivOf k (fx k ρ (Sab d ρ (J : Set X))) f (l • D) → ∃ y : X, y ^ l = (f : X)) ∧
    ∃ K₁ : IntermediateField K k, FiniteDimensional K K₁ ∧
      ∀ σ : k ≃ₐ[K] k, (∀ c ∈ K₁, σ c = c) → ∃ g : G, d g = σ ∧ ∀ x ∈ J, ρ g x = x

end S

namespace T2

variable {K k : Type} [Field K] [Field k] [Algebra K k]

def IsValidTowerPair (𝒯 : T2 K k) (l : ℕ) : Prop :=
  IsUnramifiedCurveTower l 𝒯.d 𝒯.ρ ∧ IsUnramifiedCurveTower l 𝒯.d 𝒯.ρ' ∧
    (∀ y : 𝒯.T', ∃ J : Finset 𝒯.T, ∀ g : 𝒯.Pg, (∀ x ∈ J, 𝒯.ρ g x = x) → 𝒯.ρ' g y = y) ∧
    (∃ g' ≥ 2, B.IsGenus k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) g') ∧ IsNonIsotrivial k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅))

end T2

section P

variable {k F E G : Type} [Field k] [Field F] [Field E] [Field G] [Algebra k F] [Algebra k E] [Algebra k G]

def kaA (γ : E ≃ₐ[k] E) : B.ConstantPreservingAut₃ k E :=
  ⟨γ.toRingEquiv, fun c => ⟨c, γ.commutes c⟩, fun c => ⟨c, γ.symm.commutes c⟩⟩

def pu (a : F →ₐ[k] E) : B.Pic k F →+ B.Pic k E :=
  if h : ∃ u : B.Pic k F →+ B.Pic k E, ∀ (D : B.HDiv k F) (D' : B.HDiv k E), ZarhinThetaJacobians.IsDivisorPullback₂ a D D' →
      u (QuotientAddGroup.mk D) = QuotientAddGroup.mk D' then Classical.choose h else 0

def ph (a : F →ₐ[k] E) : B.Pic k E →+ B.Pic k F :=
  if h : ∃ u : B.Pic k E →+ B.Pic k F, ∀ (D' : B.HDiv k E) (D : B.HDiv k F), ZarhinThetaJacobians.IsDivisorPushforward a D' D →
      u (QuotientAddGroup.mk D') = QuotientAddGroup.mk D then Classical.choose h else 0

end P

section K

variable {K k X G : Type} [Field K] [Field k] [Algebra K k] [Field X] [Algebra k X] [Group G]

def IsKummerClass₂ (l : ℕ) (ρ : G →* RingAut X) (N : Subgroup G) (χ : N →* kˣ) (x : B.Pic k (fx k ρ N)) : Prop :=
  ∃ (n : ℕ) (y : X) (f : fx k ρ N) (D : B.HDiv k (fx k ρ N)), y ^ l ^ n = (f : X) ∧ f ≠ 0 ∧
    B.IsDivOf k (fx k ρ N) f (l ^ n • D) ∧ x = QuotientAddGroup.mk D ∧
    ∀ g : N, ρ g y = ((χ g : kˣ) : k) • y

end K

end PadicSections.G.Mv
