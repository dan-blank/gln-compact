import Mathlib
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement02

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
class abbrev Pf (E : Type) [Group E] [TopologicalSpace E] := IsTopologicalGroup E, CompactSpace E, T2Space E, TotallyDisconnectedSpace E
section
variable {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A]
variable [MulDistribMulAction E A] (I J : Subgroup E)
def IsCocycleOn (w : E → A) : Prop := (IsLocallyConstant fun x : I => w x) ∧ ∀ x ∈ I, ∀ y ∈ I, w (x * y) = w x * x • w y
def tw (g : E) (w : E → A) : E → A := fun x => g • w (g⁻¹ * x * g)
def Bd (φ : E) (w : E → A) : Prop := ∃ (v : E → A) (a : A), IsCocycleOn I v ∧ ∀ x ∈ I, w x = tw φ v x / v x * (x • a / a)
def co (u : E → A) (g : E) : A := ∏ᶠ (c : I ⧸ J.subgroupOf I) (d : I ⧸ J.subgroupOf I) (_ : (c.out : E)⁻¹ * g * d.out ∈ J), (c.out : E) • u ((c.out : E)⁻¹ * g * d.out)
end
section
variable (p : ℕ) [Fact p.Prime]
abbrev Qb : Type := PadicAlgCl p
abbrev G0 : Type := Qb p ≃ₐ[ℚ_[p]] Qb p
def PadicInertiaSubgroup₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = 1}
def WildInertia₂ : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | ∃ n, ¬ p ∣ n ∧ z ^ n = p}
def RootsOfUnityFixer (n : ℕ) : Subgroup (G0 p) := fixingSubgroup _ {z : Qb p | z ^ n = 1}
def CyclotomicCharacterKernel : Subgroup (G0 p) := ⨅ n, RootsOfUnityFixer p (p ^ n)
variable {p} (G D : Subgroup (G0 p))
def IsFixedBySubgroup₅ (z : Qb p) : Prop := ∀ g ∈ G, g z = z
def IsFrobeniusGenerator (φ : G0 p) : Prop := φ ∈ G ∧ (∃ f > 0, ∀ z, ‖z‖ ≤ 1 → ‖φ z - z ^ p ^ f‖ < 1) ∧ G = (G ⊓ PadicInertiaSubgroup₂ p ⊔ zpowers φ).topologicalClosure
variable {E : Type} [Group E] [TopologicalSpace E] (q : E →* G0 p)
variable (H : Subgroup (G0 p × G0 p))
variable {G} {l : ℕ} [NeZero l] (θ : G →* Multiplicative (ZMod l)) (κ : G → ZMod l → ℤ_[p])
variable {S : Type} [Fintype S] (Γ : Subgroup E) (κ : S → ℕ → E → (Qb p)ˣ)
end
def A0 (T : ∀ (p : ℕ) [Fact p.Prime], Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime], T p
def ForAllOpenLocalGaloisSubgroups (T : ∀ (p : ℕ) [Fact p.Prime], Subgroup (G0 p) → Prop) : Prop := A0 fun p _ => ∀ G : Subgroup (G0 p), IsOpen (G : Set (G0 p)) → T p G
def ForAllFiniteModules (T : ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (G0 p)) (A : Type) [CommGroup A] [MulDistribMulAction G A], ℕ → Subgroup G → Subgroup G → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G =>
  ∀ (A : Type) [CommGroup A] [MulDistribMulAction G A] [Finite A] (n : ℕ) (U : Subgroup G), (∀ a : A, a ^ p ^ n = 1) → U.Normal → IsOpen (U : Set G) → (∀ g ∈ U, g.1 ∈ RootsOfUnityFixer p (p ^ n) ∧ ∀ a : A, g • a = a) →
    T p G A (p ^ n) ((PadicInertiaSubgroup₂ p).subgroupOf G) U
def L1 : Prop := A0 fun p _ => (∀ g, g ∈ PadicInertiaSubgroup₂ p ↔ ∀ z, ‖z‖ ≤ 1 → ‖g z - z‖ < 1) ∧ (∀ z : Qb p, ‖z‖ = 1 → ∃! ζ, (∃ n, ¬ p ∣ n ∧ ζ ^ n = 1) ∧ ‖z - ζ‖ < 1) ∧
  (∀ g, g ∈ WildInertia₂ p ↔ ∀ z ≠ 0, ‖g z - z‖ < ‖z‖) ∧ WildInertia₂ p ≤ PadicInertiaSubgroup₂ p ⊓ RootsOfUnityFixer p p ∧ ∀ H ∈ ({PadicInertiaSubgroup₂ p, WildInertia₂ p, CyclotomicCharacterKernel p} : Set _) ∪ Set.range (RootsOfUnityFixer p), H.Normal ∧ IsClosed (H : Set (G0 p))
def ForAllOpenPairsWithInertiaElement (T : ∀ (p : ℕ) [Fact p.Prime], Subgroup (G0 p) → Subgroup (G0 p) → (Qb p → Qb p) → Prop) : Prop := ForAllOpenLocalGaloisSubgroups fun p _ G => ∀ G' ≤ G, IsOpen (G' : Set (G0 p)) → ∀ σ ∈ G ⊓ PadicInertiaSubgroup₂ p, σ ∉ G' →
  ((G' ⊓ PadicInertiaSubgroup₂ p).subgroupOf (G ⊓ PadicInertiaSubgroup₂ p)).Normal → (G' ⊓ PadicInertiaSubgroup₂ p).relIndex (G ⊓ PadicInertiaSubgroup₂ p) = p → T p (G ⊓ PadicInertiaSubgroup₂ p) (G' ⊓ PadicInertiaSubgroup₂ p) fun x => ∏ i ∈ Finset.range p, (σ ^ i) x
def NormSurjective : Prop := ForAllOpenPairsWithInertiaElement fun _ _ J J' N => ∀ a, IsFixedBySubgroup₅ J a → ∃ x, IsFixedBySubgroup₅ J' x ∧ N x = a
def C4 : Prop := ForAllFiniteModules fun _ _ G A _ _ _ I _ => ∀ φ : G, IsFrobeniusGenerator G φ → (∀ (w : G → A) g, IsCocycleOn I w → Bd I φ (tw g w / w)) ∧ ∀ v w : G → A, Bd I φ v → Bd I φ w → Bd I φ (v / w)
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
