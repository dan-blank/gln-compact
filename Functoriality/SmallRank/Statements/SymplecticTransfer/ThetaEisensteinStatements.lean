import Functoriality.SmallRank.Statements.SymplecticTransfer.ThetaEisensteinHypotheses
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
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
def CuspidalParameterDensity : Prop := ∀ (S : Finset (Pf F S0)) (𝔤 : ∀ v : S, Fam n v.1.1), (∀ v ∉ S, OddUnram v.1 (ψ.loc v)) →
  (∀ v, (𝔤 v).IsSupercuspidalFamily₂) → (∃ u, (𝔤 u).β.r = 1) → ∀ P : MvPolynomial (Σ v : S, Fin (𝔤 v).β.r) ℂ,
  (∀ y ∈ LocalParameterPoints ψ l S 𝔤, ∀ s : ℂ, MvPolynomial.eval (fun j => (qv j.1.1.1 : ℂ) ^ (y j.1 j.2 + s)) P = 0) → P = 0
def StTheta : Prop := ∀ ΦR Φ, IsPureSchwartzTensor Φ → (∃ B r : ℝ, ∀ x, (∀ s : Finset (Fin n → F),
    ∑ y ∈ s, ‖ωH C M ΦR Φ x y‖ ≤ B * (1 + htA (prH C M x)) ^ r) ∧
    ‖ωH C M ΦR Φ x 0‖ ≤ B * AdelicIwasawaHeight (prH C M x) ^ (1 / 2 : ℝ)) ∧
  (∀ y, GenFn C M fun x => ωH C M ΦR Φ x y) ∧ GenFn C M (theta C M ΦR Φ)
def SectionOccursIn (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (du : Bool) (FR : C.G → ℂ) : Prop :=
  ∃ f, Sec C M ρ du f ∧ ∃ x0, FR = fun y => Wh C M l f (y, x0)
abbrev LocalSectionTuple := ∀ v, (M v).G → GL (Fin n) (Fv F v.1) → ℂ
def LocSec (𝒰 : PMs S0 n) (du : Bool) (fv : LocalSectionTuple ψ M) : Prop :=
  (∀ v, IsSec (M v) (if du then dualP (𝒰 v) else 𝒰 v) 0 (fv v)) ∧
  ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) ∧ IsNormalizedSphericalGL (fv v 1) ∧ ∀ x k, fv v (x * (M v).s k) = fv v x
def IsPureSection (f : AdelicMetaplecticGroup C M → ℂ) (FR : C.G → ℂ) (fv : LocalSectionTuple ψ M) : Prop :=
  ∀ x, Wh C M l f x = FR x.1 * ∏ᶠ v, fv v (x.2.1.2 v) 1
def StGSec : Prop := ∀ ρ 𝒰 du, l.Cusp ρ → IsCompL ψ l ρ 𝒰 →
  (∀ FR fv, SectionOccursIn ψ M C l ρ du FR → LocSec ψ M 𝒰 du fv → ∃ f, Sec C M ρ du f ∧ IsPureSection ψ M C l f FR fv) ∧
  ∀ f, Sec C M ρ du f → ∃ (k : ℕ) (g : Fin k → AdelicMetaplecticGroup C M → ℂ), f = ∑ j, g j ∧ ∀ j, Sec C M ρ du (g j) ∧
    ∃ FR fv, SectionOccursIn ψ M C l ρ du FR ∧ LocSec ψ M 𝒰 du fv ∧ IsPureSection ψ M C l (g j) FR fv
def SemilocalUnipotent (S0 : Finset (Pl F)) (n : ℕ) : Subgroup (SAdicSymplecticGroup F S0 n) :=
  Subgroup.closure {g | ((g, 1) : GA F S0 n) ∈ adelicUnipotentRadicalSp S0 (wtB n)}
def GammaRatioProductOne : Prop := ∀ σ 𝒲 σ' 𝒲' ρ 𝒰, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → InT ψ m σ0 σ' → IsComp ψ m σ' 𝒲' →
  l.Cusp ρ → IsCompL ψ l ρ 𝒰 → ∀ (p : GenericLocalParameters ψ 𝒰) S, UnrOff ψ p 𝒲 S → UnrOff ψ p 𝒲' S →
  ∀ (Λ : ∀ v, (p.fam v).Lam) (a b a' b' : ∀ v, (p.fam v).Z → ℂ), (∀ v ∈ S, (p.fam v).Jac (ψ.loc v) (Λ v) ∧
    IsGamma (M v) (p.fam v) (𝒲 v) (Λ v) (a v) (b v) ∧ IsGamma (M v) (p.fam v) (𝒲' v) (Λ v) (a' v) (b' v)) →
  ∀ s : ℂ, let z : ∀ v, (p.fam v).Z := fun v i => p.z v i + s
    ∏ v ∈ S, a v (z v) * gD ℒ (𝒲 v) (p.fam v) (z v) * (b' v (z v) * gN ℒ (𝒲' v) (p.fam v) (z v)) =
    ∏ v ∈ S, a' v (z v) * gD ℒ (𝒲' v) (p.fam v) (z v) * (b v (z v) * gN ℒ (𝒲 v) (p.fam v) (z v))
end SymplecticTransfer
