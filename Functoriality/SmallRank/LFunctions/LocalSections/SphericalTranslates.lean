import Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

theorem exponentBound_mono {v : Pl F} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {θ θ' : ℝ} (h : JacquetExponentBoundSp 𝒲 θ) (e : θ ≤ θ') :
    JacquetExponentBoundSp 𝒲 θ' := fun i lam a b j => (h i lam a b j).trans (by
  have : 0 ≤ δBh n v (om n i) := Real.rpow_nonneg (LC.δinv_pos _).le _
  have := (one_lt_residueCard₇ v).le
  gcongr)
theorem conv (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {σ 𝒲}
    (h1 : InT ψ m σ0 σ) (h2 : IsComp ψ m σ 𝒲) {W} (hW : W ∈ 𝒲 v) (Φ) {du f} (hf : FlatSec (M v) 𝔣 du f)
    {z : 𝔣.Z} (hz : ∀ i, 0 ≤ (sgn 𝔣 du z i).re) :
    iwasawaLOneNorm n v.1 (fun g => W g * wPhi (M v) Φ (wh (M v) 𝔣 Λ du z (f z)) g) < ⊤ := by
  obtain ⟨θ, hθ, he⟩ := I.2.2.2.1 σ 𝒲 h1 h2 v
  have J := (I.2.2.2.2.2 v).2 𝔣
  refine ((((L v).2.2.1 𝔣).2.2 (𝒲 v)).1 (max θ 0) (le_max_right _ _) (h2.1 v)
    (exponentBound_mono he (le_max_left _ _)) J.2.1 J.2.2.1 Λ hΛ du W hW Φ f hf).1 z fun i => ?_
  have : max θ 0 < 1 / 2 := max_lt hθ (by norm_num)
  linarith [hz i]
end SymplecticTransfer.LF
end
end
