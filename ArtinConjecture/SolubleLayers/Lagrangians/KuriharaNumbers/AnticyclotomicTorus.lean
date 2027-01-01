import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified
import ArtinConjecture.SolubleLayers.ZetaCocycles.RootPowers
import ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import ArtinConjecture.SolubleLayers.FittingIdeals.Points
import ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Main
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
import ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Defs
noncomputable section
namespace ArtinSoluble.AnticyclotomicTorus
variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {D : R.Setting p} {ι : Type} {L L' : LimitField p} {S S' : Set (Place p)} {c : 𝔾 p}

def cj (c : 𝔾 p) (h : ∀ g ∈ L, c * g * c⁻¹ ∈ L) : L.toSubgroup →ₜ* L.toSubgroup :=
  ⟨.mk' (fun g => ⟨c * g * c⁻¹, h g g.2⟩) fun _ _ => Subtype.ext conj_mul.symm, Continuous.subtype_mk (by fun_prop) _⟩
@[simp] lemma coe_conj_eq (h) (g : L.toSubgroup) : (cj c h g : 𝔾 p) = c * g * c⁻¹ := rfl
variable (B D ι) in
structure Input where
  two : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  (L L' : LimitField p)
  real : G.RealExt D L L'
  fld : G.IsFld D L
  fld' : G.IsFld D L'
  k : ℕ
  one_le : 1 ≤ k
  mu : ∀ g ∈ L', (p : ℤ_[p]) ^ k ∣ eps p g - 1
  (S₀ S : Set (Place p))
  sub : S₀ ⊆ S
  hp : pPlaces p ⊆ S₀
  level : IsLevel L S
  hR : D.R ⊆ S
  split : ∀ w ∈ S, D.c • w ∈ S ∧ ¬ G.Inert D L' w
  dec : ∀ w ∈ S, w ∉ pPlaces p → ∃ g : L'.toSubgroup, ↑g ∈ w.D ∧ toTor L.toSubgroup D.c S₀ (Z.incl real.le g) ≠ 1
  Q : ι → Marked p
  deep : ∀ i, (Q i).IsDeep L'
  probe : ∀ i, ∃ q : D.Probe, ∃ g ∈ L', (g • Q i).w = q.w ∧ (g • Q i).φ = q.φ ^ G.deg D.K L' q.w
  inert : ∀ i, G.Inert D L' (Q i).w
  inj : ∀ i j, (Q j).w ∈ (Q i).w.prime L' → i = j
  perm : ∀ g ∈ L, ∀ i, ∃ j, ∃ x ∈ L', x • g • Q i = Q j
  free : System.IsFree L' (S ∪ ⋃ i, (Q i).w.prime L') Q

namespace Input
variable [Fintype ι] (Y : Input B D ι) {X : R.Slice D} (I : Z.Imports B X)
abbrev U := Y.S ∪ ⋃ i, (Y.Q i).w.prime Y.L'
abbrev Γ : Type := Tor Y.L'.toSubgroup D.c Y.U
instance : IsFiniteZpModule p Y.Γ := Tor.zpFinite _ ((Y.level.mono Y.real.le).1.union (System.isPrimeSet_iUnion _))
def τ (i : ι) : Y.L'.toSubgroup := ⟨(Y.Q i).τ, (Y.deep i).isTau.1.2⟩
end Input
end ArtinSoluble.AnticyclotomicTorus
