import Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearDefs
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 : ℝ}
def Blocks.wt (β : Blocks n) : Fin n → ℤ := fun a => -(β.blk a : ℤ)
abbrev Blocks.V (β : Blocks n) (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
  (S0 : Finset (Pl F)) := adelicUnipotentRadicalGL F S0 (Fin n) β.wt
def Blocks.Finer (β' β : Blocks n) : Prop :=
  β.r < β'.r ∧ ∀ a b, β'.blk a = β'.blk b → β.blk a = β.blk b
abbrev L1 (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (β : Blocks n) :=
  ∀ i, G1 F S0 (β.B i)
def InQA (β : Blocks n) (y : L1 F S0 β) (p : AdelicGL F S0 (Fin n)) : Prop :=
  β.HasLeviComponent (fun i => (y i).1.1) p.1 ∧ β.HasLeviComponent (fun i => (y i).1.2) p.2
def FinSmooth (Φ : AdelicGL F S0 (Fin n) → ℂ) : Prop := IsOpen {h : FiniteAdelicGL₅ F S0 n | rt (1, h) Φ = Φ}
def IsBoundedContinuousCuspForm (β : Blocks n) (f : L1 F S0 β → ℂ) : Prop := Continuous f ∧ (∃ M, ∀ y, ‖f y‖ ≤ M) ∧
  ∀ i y, (∀ γ ∈ (ΓL F S0 _).subgroupOf (G1 F S0 (β.B i)), f (Function.update y i (γ * y i)) = f y) ∧
    Cuspidal ((ΓL F S0 _).subgroupOf _) (𝒩L F S0 _) fun g => f (Function.update y i g)
def LSm {β : Blocks n} (B : URep (L1 F S0 β)) (x : B.E) : Prop :=
  IsOpen {l : ∀ i, GL (β.B i) (Af F S0) | ∀ y : L1 F S0 β, (∀ i, IsNormOneLift (l i) (y i)) → B.ρ y x = x}
structure CuspidalRealisation (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i)) where
  B : URep (L1 F S0 β)
  pr : (L1 F S0 β → ℂ) →ₗ[ℂ] B.E
  dct : ∀ (f : ℕ → L1 F S0 β → ℂ) (g : L1 F S0 β → ℂ) (M : ℝ), (∀ k, IsBoundedContinuousCuspForm β (f k)) → IsBoundedContinuousCuspForm β g →
    (∀ k y, ‖f k y‖ ≤ M) → (∀ y, Tendsto (fun k => f k y) atTop (nhds (g y))) →
    Tendsto (fun k => pr (f k)) atTop (nhds (pr g))
  eqv : ∀ f y, IsBoundedContinuousCuspForm β f → pr (rt y f) = B.ρ y (pr f)
  schur : ∀ y ∈ Subgroup.center (L1 F S0 β), ∃ c : ℂ, ∀ x, B.ρ y x = c • x
  fin : ∀ x, x ≠ 0 → LSm B x → ∃ q : B.E →ₗ[ℂ] ⨂[ℂ] i, (ρ i).Y, q x ≠ 0 ∧
    ∀ x' (l : ∀ i, GL (β.B i) (Af F S0)) (y : L1 F S0 β), LSm B x' → (∀ i, IsNormOneLift (l i) (y i)) →
      q (B.ρ y x') = PiTensorProduct.map (fun i => (ρ i).π (l i)) (q x')
variable (F S0 n)
def E1Quot : Prop := ∀ wt : Fin n → ℤ, ∃ ν E, IsQ (ΓL F S0 (Fin n)) (adelicUnipotentRadicalGL F S0 (Fin n) wt) ν E ∧
  ν.IsMulRightInvariant
def E2Siegel (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι], ∃ (ω Ω : Set (AdelicGL F S0 ι)) (c : ℝ),
    IsCompact ω ∧ IsCompact Ω ∧ (∀ υ ∈ ω, ∀ i j, j ≤ i → υ.1.val i j = (1 : Matrix ι ι _) i j ∧
      υ.2.val i j = (1 : Matrix ι ι _) i j) ∧ ∀ g : AdelicGL F S0 ι, ∃ γ : GL ι F,
      ∃ υ ∈ ω, ∃ t a, ∃ k ∈ Ω, IsArchimedeanDiagonal t a ∧ (∀ i j, i ⋖ j → -c ≤ t i - t j) ∧ rationalToAdelicGL₃ γ * g = υ * a * k
def E4Spec : Prop := ∀ (β : Blocks n) (f : L1 F S0 β → ℂ), IsBoundedContinuousCuspForm β f → f ≠ 0 →
  ∃ ρ, ∃ R : CuspidalRealisation β ρ, R.pr f ≠ 0
def FlathLocalFactorGL : Prop := ∀ (β : Blocks n) (ρ : ∀ i, CuspFin F S0 (β.B i)) v, ∃ c : ∀ i, LocComp (ρ i) v,
  ∀ x : ⨂[ℂ] i, (ρ i).Y, x ≠ 0 → ∃ q : (⨂[ℂ] i, (ρ i).Y) →ₗ[ℂ] ⨂[ℂ] i, (c i).Y, q x ≠ 0 ∧
    ∀ (g : ∀ i, GL (β.B i) (Fv F v.1)) (h : ∀ i, GL (β.B i) (Af F S0)) x', (∀ i, EmbAt v (g i) (h i)) →
      q (PiTensorProduct.map (fun i => (ρ i).π (h i)) x') =
        PiTensorProduct.map (fun i => (c i).π (g i)) (q x')
variable {F S0 n}
def IsHecke (v : Pl F) (f : GL (Fin n) (Fv F v) → ℂ) : Prop := HasCompactSupport f ∧
  ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, f (k * g) = f g ∧ f (g * k) = f g
def ctQ (β : Blocks n) (v : Pl F) (f : GL (Fin n) (Fv F v) → ℂ) (l : ∀ i, GL (β.B i) (Fv F v))
    (y : GL (Fin n) (Fv F v)) : ℂ := (∏ i, (‖(l i).val.det‖ : ℂ) ^ (-2 * β.rho i)) *
  ∫ u : unipotentRadicalGL β.wt (Fv F v), f (u.1 * y) ∂normalizedHaar _ {u | u.1 ∈ IntegralGLSubgroup v (Fin n)}
def zBlk (β : Blocks n) (v : Pl F) (i : Fin β.r) : GL (Fin n) (Fv F v) :=
  dg fun a => if β.blk a = i then unif v else 1
open Classical in
def E6Satake (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (β : Blocks n) (v : Pl F) i, ∃ (N : ℕ) (f : Fin N → GL (Fin n) (Fv F v) → ℂ),
    (∀ j, IsHecke v (f j)) ∧ ∀ y, (∀ a b, β.blk a ≠ β.blk b → y.val a b = 0) →
    ∀ l : Fin N → ∀ i, GL (β.B i) (Fv F v), (∀ j, β.HasLeviComponent (l j) ((zBlk β v i ^ (j : ℕ))⁻¹ * y)) →
      (if (zBlk β v i ^ N)⁻¹ * y ∈ IntegralGLSubgroup v (Fin n) then 1 else 0) +
        ∑ j, ctQ β v (f j) (l j) ((zBlk β v i ^ (j : ℕ))⁻¹ * y) = 0
def StandardModuleWhittakerExistence (F : Type) [Field F] [NumberField F] (n : ℕ) : Prop :=
  ∀ (v : Pl F) (ψ : AddChar (Fv F v) Circle) (𝔣 : Fam n v) (z : Fin 𝔣.β.r → ℂ), Continuous ψ → ψ ≠ 1 →
    (∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, W 1 ≠ 0) ∧ (𝔣.Unr → (Antitone fun i => (z i).re) →
      ∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, W ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W = W) ∧ (Unram v ψ → W 1 = 1) ∧
        (∀ W' ∈ 𝔣.FamilyWhittakerModel ψ z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k W' = W') → ∃ c : ℂ, W' = c • W) ∧
        Submodule.span ℂ (Set.range fun g => rt g W) = 𝔣.FamilyWhittakerModel ψ z)
def InputsExt (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :
    Prop := E1Quot F S0 n ∧ E2Siegel F S0 ∧ E4Spec F S0 n ∧ FlathLocalFactorGL F S0 n ∧ E6Satake F n ∧ StandardModuleWhittakerExistence F n
variable (F S0 n)
end SymplecticTransfer
