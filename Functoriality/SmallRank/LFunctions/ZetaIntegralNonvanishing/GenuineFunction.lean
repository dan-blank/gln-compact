import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.FinitenessAndLevel
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem Θ_cont (x : AdelicMetaplecticGroup C M) : Continuous fun y => Θ (x * realCoverEmbedding C M y) := by
  have : (fun y => Θ (x * realCoverEmbedding C M y)) = fun y => (∏ w, θr (C.re w) (x.1.1 w * y w)) *
      (∏ v, θf (C.fin v) (x.1.2 v)) * ΘF x.2 := by
    funext y; simp [Θ, ΘR, realCoverEmbedding_eq]
  rw [this]
  exact ((continuous_finsetProd _ fun w _ => (θr_cont _).comp (continuous_const.mul (continuous_apply w))).mul
    continuous_const).mul continuous_const
theorem θf_open {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ) : IsOpen (N.compactStabilizer (θf N) : Set N.K') := by
  rw [N.coe_compactStabilizer]
  refine LA.open_of_nhds N _ ?_
  filter_upwards [LA.ev_ω N (LA.oS n v)] with k hk x
  rw [θf, θf, LA.ω_mul, hk]
theorem Θ_lev : Lev C M Θ := by
  refine ⟨fun v => (C.fin v).compactStabilizer (θf _), fun v => (M v).compactStabilizer (θf _), fun v => θf_open _, fun v => θf_open _,
    ?_, fun k k1 k2 k3 => funext fun x => ?_⟩
  · filter_upwards [good_ae (ψ := ψ)] with v g
    refine eq_top_iff.2 fun k _ => funext fun x => ?_
    simp only [rightTranslate_apply₂, θf, LA.ω_mul]
    rw [((M v).good g).2.2.2 k _ LA.oS_val_eq_oneO]
  · have a : ∀ v, θf (C.fin v) (x.1.2 v * k.1.2 v) = θf (C.fin v) (x.1.2 v) := fun v => by
      obtain ⟨j, hj, e⟩ := k2 v
      rw [e]; exact congrFun hj _
    have b : ∀ v, θf (M v) (x.2.1.2 v * k.2.1.2 v) = θf (M v) (x.2.1.2 v) := fun v => by
      obtain ⟨j, hj, e⟩ := k3 v
      rw [e]; exact congrFun hj _
    simp [Θ, ΘR, ΘF, k1, a, b]
theorem conj_sq {e : ℂ} (h : e * e = 1) : starRingEnd ℂ e = e := by
  rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp
theorem exists_chi (hP : PeterWeylDensity) : ∃ χ : AdelicMetaplecticGroup C M → ℂ, Gen χ ∧ (∀ x, Continuous fun y => χ (x * realCoverEmbedding C M y)) ∧
    Lev C M χ ∧ FinOn (Set.range fun k : RealCoverCompact C => realCoverEmbedding C M k.1) χ ∧ IsSiegelUnipotentInvariant χ ∧
    (∀ a x, χ (mH C M a * x) = γH C M a * ad (1 / 2) a * χ x) ∧ χ 1 ≠ 0 := by
  let _ : MeasurableSpace (RealCoverCompact C) := borel _
  have : BorelSpace (RealCoverCompact C) := ⟨rfl⟩
  let j : RealCoverCompact C →* AdelicMetaplecticGroup C M := (realCoverEmbedding C M).comp (RealCoverCompact C).subtype
  let T : AdelicMetaplecticGroup C M → ℂ := fun x => starRingEnd ℂ (Θ x)
  have Tc : ∀ x, Continuous fun k => T (x * j k) := fun x =>
    Complex.continuous_conj.comp ((Θ_cont x).comp continuous_subtype_val)
  obtain ⟨α, ac, af, -, a0⟩ := exists_leftFinite_peterWeyl_integral_ne_zero hP (Tc 1) (fun h => by simpa [T] using congrFun h 1)
  refine ⟨fun x => ∫ k, α k * T (x * j k) ∂normalizedHaar _ Set.univ, fun z x hz => ?_, fun x => ?_, ?_,
    finOn_range.2 (avg_fin j Tc ac af), fun u hu x => ?_, fun a x => ?_, a0⟩
  · have e : starRingEnd ℂ (eR z.1 * eF z.2) = eR z.1 * eF z.2 :=
      conj_sq (by rw [mul_mul_mul_comm, eR_mul_self_eq_one, eF_mul_self_eq_one, one_mul])
    simp only [T, mul_assoc z, Θ_gen z _ hz, smul_eq_mul, map_mul _ (eR z.1 * eF z.2), e, mul_left_comm (α _)]
    exact integral_const_mul _ _
  · refine cont_int (f := fun p => α p.2 * T (x * realCoverEmbedding C M p.1 * j p.2)) ((ac.comp continuous_snd).mul ?_)
    refine (Complex.continuous_conj.comp ((Θ_cont x).comp (continuous_fst.mul
      (continuous_subtype_val.comp continuous_snd)))).congr fun p => ?_
    simp [T, j, mul_assoc]
  · obtain ⟨a, b, h1, h2, h3, h4⟩ := Θ_lev (C := C) (M := M)
    refine ⟨a, b, h1, h2, h3, fun k k1 k2 k3 => funext fun x => ?_⟩
    have : ∀ y : RealCoverCompact C, x * k * j y = x * j y * k := fun y => by
      rw [mul_assoc, mul_assoc]; congr 1
      exact Prod.ext (Prod.ext (by simp [j, realCoverEmbedding_eq, k1]) (by simp [j, realCoverEmbedding_eq])) (by simp [j, realCoverEmbedding_eq])
    have e : ∀ y, Θ (y * k) = Θ y := congrFun (h4 k k1 k2 k3)
    simp only [rightTranslate_apply₂, this, T, e]
  · simp only [T, mul_assoc (nH C M u), Θ_n hu]
  · have e : starRingEnd ℂ ((γH C M a)⁻¹ * ad (1 / 2) a) = γH C M a * ad (1 / 2) a := by
      rw [map_mul, ad, Complex.conj_ofReal, Complex.inv_eq_conj (E4.γH_norm a), Complex.conj_conj]
    simp only [T, mul_assoc (mH C M a), Θ_m, map_mul _ (_ * ad _ a), e, mul_left_comm (α _)]
    exact integral_const_mul _ _
variable {l : LeviMeasureData F S0 n} {ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)}
end SymplecticTransfer.E5
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
theorem cong_P {v : Pl F} {m : ℕ} {a : GL (Fin n) (Fv F v)} {b} (h : mS a * nS b ∈ Kvc n v m) :
    a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  rw [mem_Kvc, siegelLevi_mul_siegelUnipotent_val] at h
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · simpa [Matrix.one_apply] using h (.inl i) (.inl j)
  · simpa [Matrix.one_apply, eq_comm] using h (.inr j) (.inr i)
def Dec (m : Pf F S0 → ℕ) (h : FiniteAdelicSymplecticGroup F S0 n) (a : FiniteAdelicGL₅ F S0 n) : Prop := ∃ b, ∃ j ∈ KfG S0 n m, h = mS a * nS b * j
theorem Dec.uniq {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a a'} (x : Dec m h a) (y : Dec m h a') : a⁻¹ * a' ∈ KfL S0 (Fin n) m := by
  obtain ⟨b, j, hj, e⟩ := x
  obtain ⟨b', j', hj', e'⟩ := y
  have : j * j'⁻¹ = mS (a⁻¹ * a') * nS (symCongruence ((a⁻¹ * a')⁻¹).val (-b) + b') := by
    rw [siegelUnipotent_add₂, ← mul_assoc, ← siegelUnipotent_mul_siegelLevi, siegelUnipotent_neg₂, siegelLevi_mul, siegelLevi_inv]
    have : j = (nS b)⁻¹ * (mS a)⁻¹ * h := by rw [e]; group
    rw [this, e']; group
  intro v
  have := (mul_mem hj (inv_mem hj') : j * j'⁻¹ ∈ KfG S0 n m) v
  rw [‹j * j'⁻¹ = _›, spMap_mul, spMap_siegelLevi, spMap_siegelUnipotent] at this
  exact cong_P this
theorem Dec.P {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) (a' b') : Dec m (mS a' * nS b' * h) (a' * a) := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨symCongruence (a⁻¹).val b' + b, j, hj, by
    rw [siegelUnipotent_add₂, siegelLevi_mul, mul_assoc (mS a') (mS a), ← mul_assoc (mS a), ← siegelUnipotent_mul_siegelLevi]; simp only [mul_assoc]⟩
theorem Dec.K {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) {k} (hk : k ∈ KfG S0 n m) : Dec m (h * k) a := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨b, j * k, mul_mem hj hk, mul_assoc _ _ _⟩
section
variable (m : Pf F S0 → ℕ) (κ : Matrix (Fin n) (Fin n) (RR F S0) → ℂ)
open Classical in
def F0 (V : AdelicGL F S0 (Fin n) → ℂ) (x : GA F S0 n) : ℂ := if ∃ a, Dec m x.2 a then
  (Cell n (RR F S0)).indicator (fun g => κ (piC g) * V (openCellLeviPart g, Classical.epsilon (Dec m x.2))) (toR.symm x.1) else 0
variable {m κ} {V : AdelicGL F S0 (Fin n) → ℂ}
variable (hV : ∀ k ∈ KfL S0 (Fin n) m, ∀ a, V (a * (1, k)) = V a)
include hV
end
end SymplecticTransfer.E5
end
end
