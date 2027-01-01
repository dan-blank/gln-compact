import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  (ψ : GlobalAddCharacter F S0) (m : SymplecticMeasureData F S0 n) (σ0 : Sigma0 F S0 n κ) (ℒ : LT S0 n) (M : Mps ψ n) (C : SemilocalMetaplecticCovers ψ n)
  (l : LeviMeasureData F S0 n) (ε : AdelicMetaplecticGroup C M → ℂ)
def StLine : Prop := ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ v (𝔣 𝔤 : Fam n v.1) z z' Λ Λ' a b a' b',
  𝔣.FamilyWhittakerModel (ψ.loc v) z ⊓ 𝔤.FamilyWhittakerModel (ψ.loc v) z' ≠ ⊥ → 𝔣.Jac (ψ.loc v) Λ → 𝔤.Jac (ψ.loc v) Λ' →
  IsGamma (M v) 𝔣 (𝒲 v) Λ a b → IsGamma (M v) 𝔤 (𝒲 v) Λ' a' b' → ∀ s : ℂ,
    a (fun i => z i + s) * b' (fun i => z' i + s) = a' (fun i => z' i + s) * b (fun i => z i + s)
def LocalParameterPoints (S : Finset (Pf F S0)) (𝔤 : ∀ v : S, Fam n v.1.1) : Set (∀ v, (𝔤 v).Z) :=
  {y | ∃ ρ 𝒰, l.Cusp ρ ∧ IsCompL ψ l ρ 𝒰 ∧ (∀ v : S, 𝒰 v ≤ (𝔤 v).FamilyWhittakerModel (ψ.loc v) (y v)) ∧
    ∀ v ∉ S, ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W}
def StTheta : Prop := ∀ ΦR Φ, IsPureSchwartzTensor Φ → (∃ B r : ℝ, ∀ x, (∀ s : Finset (Fin n → F),
    ∑ y ∈ s, ‖ωH C M ΦR Φ x y‖ ≤ B * (1 + htA (prH C M x)) ^ r) ∧
    ‖ωH C M ΦR Φ x 0‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (1 / 2 : ℝ)) ∧
  (∀ y, GenFn C M fun x => ωH C M ΦR Φ x y) ∧ GenFn C M (theta C M ΦR Φ)
abbrev LocalSectionTuple := ∀ v, (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def SemilocalUnipotent (S0 : Finset (Pl F)) (n : ℕ) : Subgroup (SAdicSymplecticGroup F S0 n) :=
  Subgroup.closure {g | ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n)}
end SymplecticTransfer
