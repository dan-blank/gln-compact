import Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ}
abbrev LocalSectionFamilies (M : Mps ψ n) := ∀ v, ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def IsPureSchwartzTensor (Φ : (v : Pf F S0) → SchwartzBruhatSpace n v.1) : Prop := ∀ᶠ v in cofinite, (Φ v).1 = integralVectorIndicator n v.1
def GlobSec (M : Mps ψ n) (P : ∀ v : Pf F S0, Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)) (b0 : ℝ) (sg : ℤ)
    (f : LocalSectionFamilies M) : Prop := (∀ v, HolSec (M v) (P v) b0 sg (f v) ∧ ∀ W ∈ P v, ∀ u, UniT u → ∀ a,
      W (u * a) = (ψ.loc v (supA u.val) : ℂ) * W a) ∧
  ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) ∧ SphSec (M v) b0 sg (f v)
def ιG (S0 : Finset (Pl F)) (γ : Sp n F) : GA F S0 n := (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ)
variable (ψ σ0) (m : SymplecticMeasureData F S0 n)
def StCount (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ Ω : Set (GA F S0 n), IsCompact Ω → ∃ C r : ℝ, ∀ g x,
  {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω}.Finite ∧
  (Set.ncard {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} : ℝ) ≤ C * (1 + htA g) ^ r
open Classical in
structure GCover (M : Mps ψ n) where
  C : Cover F n
  x : ∀ v, C.G →* (M v).G
  projLocalComponent : ∀ v g, ((M v).pr (x v g)).val = (C.pr g).map (toV v.1)
  ae : ∀ g, ∀ᶠ v in cofinite, ∃ k, x v g = (M v).s k
  surj : ∀ γ ∈ Sp n F, ∃ g, C.pr g = γ
  projMapOne : C.pr 1 = 1
  localComponent_leviLift : ∀ v a, x v (C.mt a) = (M v).mt (GeneralLinearGroup.map (toV v.1) a)
  localComponent_unipotentLift : ∀ v b, b.IsSymm → ∃ b' : Sym n (Fv F v.1), b'.1 = b.map (toV v.1) ∧ x v (C.nt b) = (M v).nt b'
  γψ_eq : ∀ a : F, a ≠ 0 → (∀ᶠ v in cofinite, (M v).γψ (toV v.1 a) = 1) ∧
    C.γψ a = ∏ᶠ v, (M v).γψ (toV v.1 a)
  ε_eq : ∀ z, C.pr z = 1 → (∀ᶠ v in cofinite, x v z = 1) ∧ C.ε z = ∏ᶠ v, if x v z = 1 then (1 : ℂ) else -1
  γ0 : ℂ
  ω : Weil ψ.toPsi C γ0
  Φ : ω.𝒮 → ∀ v : Pf F S0, SchwartzBruhatSpace n v.1
  pure : ∀ s, IsPureSchwartzTensor (Φ s)
  ev_act : ∀ g s y, ω.ev (ω.act g s) y = ∏ᶠ v, ((M v).ω (x v g) (Φ s v)).1 fun i => toV v.1 (y i)
  l43 : ∀ (𝓕 : Frames F S0 n) (lift : 𝓕.Lag → C.G), (∀ L, C.pr (lift L) = 𝓕.g L) →
    WeilRepIndicatorProperties 𝓕 fun L r' N => ω.ev (ω.act (lift L) (ω.ind r' N))
variable {ψ σ0 m} in
def StK {ℒ : LT S0 n} {φ : Datum F S0 n b0} {M : Mps ψ n} (pk : LocalPack ψ m σ0 ℒ φ M) : Prop :=
  ∀ ς, b0 + 1 < ς → ∃ u, 0 < u ∧ pk.k ς u ≠ 0
def AllG (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (_ : GlobalAddCharacter F S0) (_ : SymplecticMeasureData F S0 n), Sigma0 F S0 n κ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ), 1 ≤ n → InputsAB ψ m → Q F S0 n κ ψ m σ0
def ForAllLocalData (Q : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) (κ : ℝ)
    (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (b0 : ℝ) (ℒ : LT S0 n) (φ : Datum F S0 n b0)
    (M : Mps ψ n), LocalPack ψ m σ0 ℒ φ M → Prop) : Prop :=
  AllG fun F _ _ _ S0 n κ ψ m σ0 => ∀ (b0 : ℝ) (ℒ : LT S0 n) (φ : Datum F S0 n b0) (M : Mps ψ n)
    (pk : LocalPack ψ m σ0 ℒ φ M), 0 ≤ b0 → Q F S0 n κ ψ m σ0 b0 ℒ φ M pk
def LocalDataObligation : Prop := ForAllLocalData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ pk => StK pk
def TCount : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ),
  StCount S0 n
end SymplecticTransfer
