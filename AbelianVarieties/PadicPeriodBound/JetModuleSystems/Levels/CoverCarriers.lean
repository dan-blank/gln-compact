import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.AmbientsPlaces

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
open MumfordTateTateForms.AW (VI)
def zm {w : ℕ} (𝒮 : U.PrimeJetSystems A w) (q : Nat.Primes) (t a b : ℝ) {σ : Type} [Fintype σ] (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) : (A.res q).M.F :=
  if h : ∃ E : σ → NameSampleSpace → ZMod (q.1 ^ w), U.Hat t E V then U.zs 𝒮 q t a b d h.choose else 0
namespace Cx
variable (c : Cx A T x)
abbrev pw {c : Cx A T x} (v : Win c.F) (i j : ℕ) : ℕ := (v j).p.1 ^ i

section
variable {c} (v : Win c.F) {σ : Type} [Fintype σ]
abbrev CoverAuxiliaryType := c.ModulusAmbientIndex fun j => (v j).p.1
abbrev Wt (j : ℕ) (R : Type) := WittVector (v j).p.1 R
def affM (j : ℕ) {R : Type} [CommRing R] (g : ℕ → BlockAffineMaps n (c.J j) R) : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.aff (2 * k) (fun r => big (g r)) fun r e => (g r).b e.1 e.2)
def tauM (j : ℕ) {R : Type} [CommRing R] (h : BlockAffineMaps n (c.J j) (Wt v j R)) : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R :=
  matP _ _ (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) (big h) fun e => h.b e.1 e.2)
def gamM (j : ℕ) (R : Type) [CommRing R] : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R := matP _ _ (MumfordTateTateForms.AW.gam (v j).p.1 (2 * k) _ R)
def form (j : ℕ) (u : c.SecondLevelIndexType j → ℤ) (e : Le n (c.J j) → ℤ) (ω : NameSampleSpace) : ℤ := ∑ y, e y.1 * u y * c.ξ j y.2 ω
abbrev Fm (c : Cx A T x) (σ : Type) := ∀ j, σ → Le n (c.J j) → ℤ
def Hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) (y : c.K.S.X (CoverAuxiliaryType v)) : Prop := y ∈ c.HeightIndexedElementSet (fun j => c.wt (pw v 1) j * c.τ j ^ 2) _ ∧ ∀ᶠ P in c.mostP,
  (c.pl P).S.op (ι := CoverAuxiliaryType v) (κ := CoverAuxiliaryType v) (fun j s e => ∏ y, ((s.1 y : ℕ) : (P j).k) ^ (e.1 y : ℕ)) (c.red P y) = (c.pl P).S.par (ι := CoverAuxiliaryType v) fun j s =>
    zm c.𝒮₁ (P j).p (c.lg j) (c.Q j ^ (2 * k - 1 - r) * c.a₀ j) (c.Q j ^ (2 * k - 1 - r) * c.sc 4 j) (fun _ => 1) fun α =>
      form j (fun y => if h : r < 2 * k then (s.1 (y, ⟨r, h⟩) : ℕ) else 0) (e j α) + f j α
def hon (r : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := @epsilon _ ⟨0⟩ (Hon v r e f)
def run (i d : ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := boxSum (fun r => hon v (i + r) e f) d
def node (j : ℕ) (e : (CoverAuxiliaryType v).ι j) : c.SecondLevelIndexType j → ℤ := MumfordTateTateForms.AW.node (v j).p.1 (2 * k) (fun _ d => d) fun y => e.1 y / pw v (2 * k - 1 - y.2) j
def jet (j : ℕ) (R : Type) [CommRing R] : Matrix ((CoverAuxiliaryType v).ι j) ((CoverAuxiliaryType v).ι j) R := fun e' e =>
  (MumfordTateTateForms.AW.tau (v j).p.1 (2 * k) 1 (fun y => (node v j e' y : Wt v j R)) (.monomial e.mo 1)).coeff
    (Finsupp.equivFunOnFinite.symm fun y => e'.1 y % pw v (2 * k - 1 - y.2) j)
def zq (j : ℕ) (d : σ → ℕ) (V : σ → NameSampleSpace → ℤ) := zm c.𝒮 (v j).p (c.lg j) (c.a₀ j) (c.sc 4 j) d V
def nz (d : σ → ℕ) (e : c.Fm σ) (f : ℕ → σ → NameSampleSpace → ℤ) : (c.pl v).S.X (CoverAuxiliaryType v) :=
  inv _ ((c.pl v).S.op (κ := CoverAuxiliaryType v) fun j => jet v j _) ((c.pl v).S.par (ι := CoverAuxiliaryType v) fun j s => zq v j d fun α => form j (node v j s) (e j α) + f j α)
variable (c)
def sg (ρ : ∀ j, σ → Le n (c.J j)) : c.Fm σ := fun j α => Pi.single (ρ j α) 1
def row (r : ℕ) : c.Fm (Fin n) := c.sg fun _ a => (some a, ix _ r)
def neg (i j : ℕ) (a : Fin n) (ω : NameSampleSpace) : ℤ := -(c.Z j (some a, ix _ i) ω).val
end
structure CommutativeCoefficients (R : ℕ → Type) [∀ j, CommRing (R j)] where
  ν : ExponentialSizeIndexSets c.b
  𝔞 : ℕ → Type
  [ring : ∀ j, CommRing (𝔞 j)]
  r : ∀ j, 𝔞 j →+* Matrix (ν.ι j) (ν.ι j) (R j)
attribute [instance] CommutativeCoefficients.ring
variable {c}
variable (c)
end Cx

end JetModuleSystems.S
