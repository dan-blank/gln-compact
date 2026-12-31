import Functoriality.SmallRank.LFunctions.LocalSections.HolomorphicSections
import Functoriality.SmallRank.LFunctions.LocalSections.SphericalLine
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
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
theorem one_lt_re_add_of_abs_re_le {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {s : ℂ} (hs : b0 + 1 < s.re) (i) : 1 < (z i + s).re := by
  have := (abs_le.1 (hz i)).1
  simp only [Complex.add_re]; linarith
theorem posB {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {s : ℂ} (hs : b0 + 1 < -s.re) (i) : (z i + s).re < -1 := by
  have := (abs_le.1 (hz i)).2
  simp only [Complex.add_re]; linarith
end SymplecticTransfer.LF
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {b0 κ : ℝ}
  {ψ : GlobalAddCharacter F S0} {m : SymplecticMeasureData F S0 n} {σ0 : Sigma0 F S0 n κ} {ℒ : LT S0 n} {M : Mps ψ n}
  {c : WMs S0 n → Pf F S0 → ℂ} {v : Pf F S0} {𝔣 : Fam n v.1} {Λ : 𝔣.Lam}

theorem transl (I : InputsLoc ψ m σ0 ℒ M) (L : LocAll ψ M) (hΛ : 𝔣.Jac (ψ.loc v) Λ) {z : 𝔣.Z}
    (hz : ∀ i, |(z i).re| ≤ b0) (du) {f} (hf : FlatSec (M v) 𝔣 du f) {g : ℂ → _} {κ0 : ℂ} (hκ : κ0 ≠ 0)
    (hg : ∀ s, wh (M v) 𝔣 Λ du (fun i => z i + s) (f fun i => z i + s) = κ0 • g s) (x : (M v).G) (d : ℂ) :
    HolSec (M v) (PP du (𝔣.FamilyWhittakerModel (ψ.loc v) z)) b0 (sg du) (fun s => untwistByDetPower (sg du * s) (d • rt x (g s))) ∧
    ∀ σ 𝒲, InT ψ m σ0 σ → IsComp ψ m σ 𝒲 → ∀ W ∈ 𝒲 v, ∀ Φ (s : ℂ), b0 + 1 < sg du * s.re →
      Zeta (M v) W Φ (untwistByDetPower (sg du * s) (d • rt x (g s))) =
        d * Zeta (M v) (rt ((M v).pr x)⁻¹ W) ((M v).ω x⁻¹ Φ) (g s) := by
  have J := (I.2.2.2.2.2 v).2 𝔣
  have hF := ((L v).1.2.2 𝔣).1
  have hg' : ∀ s, g s = κ0⁻¹ • wh (M v) 𝔣 Λ du (fun i => z i + s) (f fun i => z i + s) := fun s => by
    rw [hg, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  refine ⟨?_, fun σ 𝒲 h1 h2 W hW Φ s hs => ?_⟩
  · obtain ⟨k, ρ, f', hρ, e⟩ := (hF.2.2.2.2.2.1 du f hf).2 x
    convert holomorphicSection_whittakerCombinationOnLine hF ((L v).2.1.2 𝔣).2 J.2.1 J.2.2.1 hΛ du hz
      (r := fun l s => d * κ0⁻¹ * ρ l fun i => z i + s)
      (fun l => line_ent (one_lt_residueCard₇ v.1) ((LocalFactorsTheory.Laurent.const _).mul (hρ l).1) z) fun l => (hρ l).2 using 3
    funext y a
    have := congrFun (e fun i => z i + ‹ℂ›) y
    simp only [rt] at this
    simp only [hg', whittakerCombinationOnLine, Pi.smul_apply, wh, Finset.sum_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    simp only [show ∀ (G : (M v).G → GL (Fin n) (Fv F v.1) → ℂ), rt x G y = G (y * x) from fun _ => rfl,
      Pi.smul_apply, wh, this, Finset.sum_apply, rightTranslate_sum, rightTranslate_smul, map_sum, map_smul, smul_eq_mul]
  · have w := (hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ (hf.1 fun i => z i + s)
    rw [zeta_untwist, zeta_smul, hg', rightTranslate_smul, zeta_smul, zeta_smul, zeta_rightTranslate (I.2.2.2.2.2 v).1 (L v).1.1 (h2.1 v)
      hW Φ w.1 w.2 x (conv I L hΛ h1 h2 ((h2.1 v).1.1 _ W hW) _ hf fun i => ?_)]
    cases du
    · simpa [sgn] using (zero_le_one.trans (one_lt_re_add_of_abs_re_le hz (by simpa [sg] using hs) i).le)
    · have := posB hz (by simpa [sg] using hs) i
      simp only [sgn, if_true, Pi.neg_apply, Complex.neg_re]; linarith
end SymplecticTransfer.LF
end
end
