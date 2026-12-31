import Functoriality.SmallRank.Statements.SymplecticTransfer.TestFunctionHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {σ0 : Sigma0 F S0 n κ}
abbrev LocalSectionFamilies (M : Mps ψ n) := ∀ v, ℂ → (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def IsPureSchwartzTensor (Φ : (v : Pf F S0) → SchwartzBruhatSpace n v.1) : Prop := ∀ᶠ v in cofinite, (Φ v).1 = integralVectorIndicator n v.1
def ιG (S0 : Finset (Pl F)) (γ : Sp n F) : GA F S0 n := (toLocalProductGroup γ, spMap (toFiniteAdelesAway F S0) γ)
variable (ψ σ0) (m : SymplecticMeasureData F S0 n)
def StCount (S0 : Finset (Pl F)) (n : ℕ) : Prop := ∀ Ω : Set (GA F S0 n), IsCompact Ω → ∃ C r : ℝ, ∀ g x,
  {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω}.Finite ∧
  (Set.ncard {γ : Sp n F | g⁻¹ * ιG S0 γ * x ∈ Ω} : ℝ) ≤ C * (1 + htA g) ^ r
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
