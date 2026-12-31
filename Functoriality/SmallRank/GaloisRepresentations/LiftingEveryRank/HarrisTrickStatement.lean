import Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.Defs

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HarrisFields Fil
structure IsPlaceCMType (l : ℕ) (K : Fld) (Φ : Set (Ideal Zb)) : Prop where
  max : ∀ P ∈ Φ, P.IsMaximal ∧ (l : Zb) ∈ P
  inv : ∀ P ∈ Φ, ∀ g ∈ Gal K, g • P ∈ Φ
  cj : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ s ∈ Gal (kp K), s ∉ Gal K → (P ∈ Φ ↔ s • P ∉ Φ)
structure HarrisFieldsEveryRank (c : ℕ) (L M Mt L₂ : Fld) (σ : Fin c → G) : Prop where
  pos : 0 < c
  fdL : Fd L
  fdM : Fd M
  le : L ≤ M
  two : (L₂ = L ∧ Mt = M) ∨ (Step 2 L L₂ ∧ Step 2 M Mt)
  twr : FieldTower₃ L₂ Mt
  cap : Gal Mt = Gal M ⊓ Gal L₂
  mem : ∀ j, σ j ∈ Gal L₂ ∧ σ j ∈ Gal (kp L₂)
  real : ∀ j, ∀ c', GreenbergWilesCohomology.Conj c' → (σ j)⁻¹ * c' * σ j * c' ∈ Gal Mt
  rep : ∀ g ∈ Gal L, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  nor : ∀ g ∈ Gal (kp L), ∀ h ∈ Gal Mt, g * h * g⁻¹ ∈ Gal Mt
  comm : ∀ a ∈ Gal L₂, ∀ b ∈ Gal L₂, a * b * a⁻¹ * b⁻¹ ∈ Gal Mt
variable {l : ℕ} [Fact l.Prime]
def sw (Φ : Set (Ideal Zb)) (τ : Qb →+* Ql l) (x y : ℤ) : ℤ := if ∃ P ∈ Φ, Induces τ P then x else y
def characterInfinityType {c : ℕ} (ι : Ql l ≃+* ℂ) (Φ : Set (Ideal Zb)) (e : ℕ) (w : Fin c → ℤ) (φ : Qb →+* ℂ) : Multiset ℂ :=
  Finset.univ.val.map fun j => ((e - sw Φ (ι.symm.toRingHom.comp φ) (w j) (2 * e - w j) : ℤ) : ℂ)
variable (l) in
def htx (Φ : Set (Ideal Zb)) (n s : ℕ) (a : ℤ) : HodgeTateWeightFamily l :=
  fun τ => (Multiset.range n).map fun j : ℕ => sw Φ τ (a + s * j) (n - 1 - (a + s * j))
def InfinityTypeMatchesHodgeTate {K : Fld} [NumberField K] {n : ℕ} (ι : Ql l ≃+* ℂ) (π : Cusp K (Fin n)) (h : HodgeTateWeightFamily l) : Prop :=
  ∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = (h (ι.symm.toRingHom.comp φ)).map fun x : ℤ => ((n : ℂ) - 1) / 2 - x
def stepProductWeight (m u s : ℕ) (y : ℤ) (j : Fin (m * u)) : ℤ :=
  y + s * ((finProdFinEquiv.symm j).1 : ℕ) + ((finProdFinEquiv.symm j).2 : ℕ)
structure Fil {c : ℕ} (L M Mt L₂ : Fld) [NumberField M] (σ : Fin c → G) (ι : Ql l ≃+* ℂ) (e : ℕ) (Φ : Set (Ideal Zb))
    (w : Fin c → ℤ) (D : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1)) :
    Prop where
  conjSelfDual₂ : IsUnitaryConjSelfDual χ
  att : PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ)
  ind : TensorProductLifting.IsInd L M σ θ W
  rep : IsRep (Gal L) W
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen W)
  polM : IsPolarisedOnTraces₂ (2 * e) (kp M) M (eps l) (gen (c1 θ))
  inf : ∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
    (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
      characterInfinityType ι Φ e w φ
  auxiliary_property : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Sph χ P ∧ Ine P ⊓ Gal L ≤ Gal Mt ∧
    ((l : Zb) ∉ P → Unram L P W)
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt ∧ PadicHodge.D.cris c l L P W ∧
    PadicHodge.D.dR c l L P W fun τ => Finset.univ.val.map fun j => sw Φ τ (w j) (2 * e - w j)
end AutomorphyLifting.E
