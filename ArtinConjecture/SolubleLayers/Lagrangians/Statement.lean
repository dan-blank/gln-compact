import ArtinConjecture.SolubleLayers.Lagrangians.Identities
import ArtinConjecture.SolubleLayers.Lagrangians.UnitBall
import ArtinConjecture.SolubleLayers.ZetaCocycles.Family
noncomputable section
namespace ArtinSoluble.T
open Filter Ultra Z
variable {p : ℕ} [Fact p.Prime]

variable (p) in
abbrev UltrapowerIntegers : Type := Ball (Ultra ℂ_[p])

def OverReal (K : Subgroup (𝔾 p)) (c σ : 𝔾 p) : Prop := c⁻¹ * (σ⁻¹ * complexConjugation p * σ) ∈ K

structure Setting (B : Base p) (ι Γ : Type) [CommGroup Γ] [TopologicalSpace Γ] where
  seven_le : 7 ≤ p
  two_split : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  m : ℕ
  one_le : 1 ≤ m
  K : LimitField p
  le_E : ∀ g ∈ K, toAbsoluteGalois p g ∈ B.E
  mu : ∀ g ∈ K, (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p g - 1
  c : 𝔾 p
  conj_mem : ∀ g ∈ K, c * g * c⁻¹ ∈ K
  sq : c * c ∈ K
  not_mem : toAbsoluteGalois p c ∉ B.E
  eps_c : (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p c + 1
  r₂ : 8 ∣ Nat.card {σ : 𝔾 p ⧸ K.toSubgroup // ¬ OverReal K c σ.out}
  half : K.toSubgroup →ₜ* ℤ_[p]ˣ
  half_sq : ∀ g, half g ^ 2 = ArtinSoluble.eps p g
  half_one : ∀ g, (p : ℤ_[p]) ∣ half g - 1
  S : Set (Place p)
  level : IsLevel K S
  split : ∀ w ∈ S, c • w ∈ S ∧ ¬ Inert K c w
  q : ι → Marked p
  deep : ∀ i, (q i).IsDeep K
  inert : ∀ i, Inert K c (q i).w
  distinct : ∀ i j, (q i).w ∈ (q j).w.prime K → i = j
  zpFinite : IsFiniteZpModule p Γ
  torsionFree : IsMulTorsionFree Γ
  γ : K.toSubgroup →ₜ* Γ
  surj : Function.Surjective γ
  anti : ∀ g h : K.toSubgroup, (h : 𝔾 p) = c * g * c⁻¹ → γ h = (γ g)⁻¹
  unr : UnrOut (S ∪ ⋃ i, (q i).w.prime K) γ
  free : IsFreeFamily p fun i => γ ⟨(q i).τ, (deep i).isTau.1.2⟩

namespace Setting
variable {B : Base p} {ι Γ A : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CommRing A]
  (X : Setting B ι Γ)
def r : ℕ := p * (X.K.toSubgroup.index / 2)
def τ (i : ι) : Γ := X.γ ⟨(X.q i).τ, (X.deep i).isTau.1.2⟩
def ker (J : Finset ι) : Subgroup Γ := (Subgroup.closure (X.τ '' (↑J)ᶜ)).topologicalClosure
abbrev Tor (J : Finset ι) : Type := Γ ⧸ X.ker J
def down (J : Finset ι) : X.Tor J →ₜ* X.Tor ∅ :=
  ⟨QuotientGroup.map _ _ (.id Γ) (Subgroup.topologicalClosure_mono (Subgroup.closure_mono (Set.image_mono (by simp)))),
    continuous_quot_lift _ continuous_quot_mk⟩
def modulus (J : Finset ι) : Set (Place p) := X.S ∪ ⋃ i ∈ J, (X.q i).w.prime X.K
variable (A) in
abbrev Series : Type := ∀ J : Finset ι, Iwasawa A (X.Tor J)
def IsLead (Θ : X.Series A) (D : Finset ι → Iwasawa A (X.Tor ∅)) : Prop :=
  ∀ J, ∃ Θ', Θ J = Θ' * ∏ i ∈ J, (Iwasawa.of A (X.τ i : X.Tor J) - 1) ∧ Iwasawa.push A (X.down J) Θ' = D J
structure IsForms (π : ℕ → Form) : Prop where
  field : IsFieldSeq X.K.toSubgroup fun n => (π n).G
  rank : ∀ᶠ n in NatHyperfilter, (π n).N = p
  polarised : ∀ c' : ℕ → GQ, X.c⁻¹ * ofSeq p c' ∈ X.K → ∀ᶠ n in NatHyperfilter, (π n).Polarised (c' n)
  gap : (∃ σ, OverReal X.K X.c σ) → ∃ σ : ℕ → GQ, OverReal X.K X.c (ofSeq p σ) ∧
    ∀ᶠ n in NatHyperfilter, ∀ k ∈ (π n).wt (σ n), k + 1 ∉ (π n).wt (σ n)
  unr : ∀ v, Place.ofSeq p v ∉ X.S → ∀ᶠ n in NatHyperfilter, (π n).Unr (v n)

end Setting

def HasClassical {A : Type} [CommRing A] (pts : Set (A →+* UltrapowerIntegers p)) : Prop :=
  ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O)
    (_ : IsAdicComplete (IsLocalRing.maximalIdeal O) O) (j : O →+* UltrapowerIntegers p) (l : ℕ)
    (f : MvPowerSeries (Fin l) O →+* A) (a : A),
    Function.Injective j ∧ IsLocalHom j ∧ Function.Injective f ∧ f.Finite ∧ a ≠ 0 ∧
    ∀ x : A →+* UltrapowerIntegers p, (∀ c, x (f (MvPowerSeries.C c)) = j c) →
      (∀ i, ∃ k, (1 + x (f (MvPowerSeries.X i))) ^ p ^ k = 1) → x a ≠ 0 → x ∈ pts

namespace Setting
variable {B : Base p} {ι Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  (X : Setting B ι Γ) (F : Flip B) (τ : GQ)

structure Flipped : Prop where
  fixed : IsFixedField X.K.toSubgroup
  le_k : ∀ g ∈ X.K, toAbsoluteGalois p g ∈ F.k
  real : ∃ σ, OverReal X.K X.c σ
  conj_k : Qb.conj⁻¹ * toAbsoluteGalois p X.c ∈ F.k
  induces : F.Induces τ
  deep : ∀ w ∈ X.S, w ∉ pPlaces p → w.IsDeep X.K
  basis : X.ker ∅ = ⊤
  trivialOnDecomposition : ∀ w ∈ pPlaces p, ∀ g : X.K.toSubgroup, ↑g ∈ w.D → X.γ g = 1

def d : ℕ := p * (X.K.toSubgroup.index / F.k.toSubgroup.index)

structure Pair where
  π : ℕ → Form
  forms : X.IsForms π
  weight : ∃ k : GQ → Finset ℤ, ∀ᶠ n in NatHyperfilter, (π n).wt = k
  unr_mixed : ∀ᶠ n in NatHyperfilter, ∀ v ∈ F.mixed, (π n).Unr v
  α : ℕ → GQ → ℂ_[p]
  η : X.K.toSubgroup → Ultra ℂ_[p]
  lim : IsFnSeq η α
  char : ∃ S', IsSetSeq X.S S' ∧ ∀ᶠ n in NatHyperfilter, IsChar (π n).G (S' n) (α n)
  central : ∀ᶠ n in NatHyperfilter, ∀ g ∈ X.K,
    α n (toAbsoluteGalois p (X.c * g * (X.c * g))) = -algebraMap ℚ_[p] ℂ_[p] ((ArtinSoluble.eps p (X.c * g) : ℤ_[p]) : ℚ_[p])
  bounded : ∃ α₀ : GQ → ℂ_[p], ∀ᶠ n in NatHyperfilter, ∀ v : QPlace, v.char = p → ∀ g ∈ v.I ⊓ (π n).G, α n g = α₀ g
  e : ℕ
  critical : ∀ᶠ n in NatHyperfilter, ∃ π', (π n).IsTwist B.ι (α n) π' ∧ π'.Critical (F.type τ) ∧
    (e : ℤ) = ∑ᶠ (σ : GQ ⧸ π'.G) (_ : σ.out ∈ F.embeddingsOver₂ (Qb.conj * τ)), ∑ k ∈ π'.wt σ.out, (2 * k - 1)

namespace Pair
variable {X F τ} (Y : X.Pair F τ) (θ : X.K.toSubgroup →ₜ* ℂ_[p])
def twist (g : X.K.toSubgroup) : Ultra ℂ_[p] := Y.η g * algebraMap ℂ_[p] _ (θ g)
end Pair
end Setting

variable (p) in
def Steps (k₀ : ℕ) (k : GQ → Finset ℤ) : Prop :=
  ∃ κ : ℕ, k₀ ≤ κ ∧ ∀ g, ∃ a : ℤ, k g = (Finset.range p).image fun i : ℕ => a + κ * i

end ArtinSoluble.T
