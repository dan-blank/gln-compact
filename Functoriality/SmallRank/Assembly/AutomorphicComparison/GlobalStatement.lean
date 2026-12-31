import Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalStatement
open NumberField IsDedekindDomain Matrix Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
abbrev localComponentRep {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (AdelicSymplecticBasics.Pl F)}
    {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {ρ : SymplecticTransfer.CuspFin F S0 ι} {v : SymplecticTransfer.Pf F S0}
    (c : SymplecticTransfer.LocComp ρ v) : Rp (GLv ι v.1) := ⟨c.Y, c.π⟩

structure Glob {W : AutomorphicData} (R : LLC W) (K : TotallyRealSubfield) (n : ℕ) (lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ) (v₀ : TotallyRealFieldFinitePlace K) where
  ψ : SymplecticTransfer.GlobalAddCharacter K.K {v₀}
  m : SymplecticTransfer.SymplecticMeasureData K.K {v₀} n
  σ0 : SymplecticTransfer.Sigma0 K.K {v₀} n 0
  ℒ : SymplecticTransfer.LT (F := K.K) {v₀} n
  M : SymplecticTransfer.Mps ψ n
  C : SymplecticTransfer.SemilocalMetaplecticCovers ψ n
  l : SymplecticTransfer.LeviMeasureData K.K {v₀} n
  ε : SymplecticTransfer.AdelicMetaplecticGroup C M → ℂ
  tau : Submodule ℂ (SymplecticTransfer.GA K.K {v₀} n → ℂ) → W.Cusp K
  T_eq : ∀ τ, τ ∈ W.T K n lam v₀ ↔ ∃ σ, SymplecticTransfer.InT ψ m σ0 σ ∧ tau σ = τ
  tau0 : ∀ σ σ', SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.InT ψ m σ0 σ' → W.par (tau σ) (.inl v₀) = W.par (tau σ') (.inl v₀)
  Lε : ∀ σ 𝒲, SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.IsComp ψ m σ 𝒲 → ∀ v β i (δ : SymplecticTransfer.SqInt v.1 (β.B i)) (s : ℂ),
    (ℒ v (𝒲 v) β i δ).P.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) =
      ParameterLFactorInv (tenP (W.par (tau σ) (.inl v.1)) (R.rec' (squareIntegrableRep δ))) s ∧
    (ℒ v (𝒲 v) β i δ).Pd.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-s)) =
      ParameterLFactorInv (tenP (W.par (tau σ) (.inl v.1)) (dualP (R.rec' (squareIntegrableRep δ)))) s ∧
    (ℒ v (𝒲 v) β i δ).c * (SymplecticTransfer.qv v.1 : ℂ) ^ (-((ℒ v (𝒲 v) β i δ).k * s)) =
      parameterEpsilon (tenP (W.par (tau σ) (.inl v.1)) (R.rec' (squareIntegrableRep δ))) s
  ck : ∀ σ 𝒲, SymplecticTransfer.InT ψ m σ0 σ → SymplecticTransfer.IsComp ψ m σ 𝒲 → ∀ v, ∃ θ : ℝ, SymplecticTransfer.SubInd v.1 (𝒲 v) θ ∧
    (θ = 0 ∨ ∃ a ∈ W.par (tau σ) (.inl v.1), a.2 = θ)
  lead : ∀ w, LeadExp (σ0.re w) (lam w)
  gen : SymplecticTransfer.IsGenericAtExceptionalPlaces ψ m σ0

structure Glob.Inputs {W : AutomorphicData} {R : LLC W} {K n lam v₀} (G : Glob R K n lam v₀) : Prop where
  ab : SymplecticTransfer.InputsAB G.ψ G.m
  ext : SymplecticTransfer.InputsExt K.K {v₀} n
  loc : SymplecticTransfer.InputsLoc5 G.ψ G.m G.σ0 G.ℒ G.M
  lb : SymplecticTransfer.LBasic G.ψ G.m G.σ0 G.ℒ
  eis : SymplecticTransfer.InputsEis G.ψ G.m G.σ0 G.ℒ G.M G.C G.l G.ε
  sym : ∀ φ : SymplecticTransfer.Datum K.K {v₀} n (1 / 2), TemperedForms.IsTemperedDatum φ → TemperedForms.InSym G.ψ φ
  xi : XiLow n
end AutomorphicComparison
