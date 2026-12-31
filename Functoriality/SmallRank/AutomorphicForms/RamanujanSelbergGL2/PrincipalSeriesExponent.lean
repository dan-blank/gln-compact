import Functoriality.SmallRank.PadicGroups.TemperedGL2.AtkinOperatorPrincipalSeries
import Functoriality.SmallRank.PadicGroups.TemperedGL2.Dichotomy
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Computation
import Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.LocalVector
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.Assembly.RamanujanSelbergGL2.Main
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.DefinitionProperties
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Defs
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.LatticeCuspMeans
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.HeckeCosetProperties
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.LocalEmbeddings
import Functoriality.SmallRank.PadicGroups.TemperedGL2.UnipotentFixedVectors
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Functoriality.SmallRank.PadicGroups.TemperedGL2.Main
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.HeckeCosets
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
namespace TemperedRankTwoDichotomy
variable {K : Type} [Field K] [NumberField K]
theorem flath_j (π : Cusp K (Fin 2)) (v : Pl K) : ∃ (ρ : Rp (GLv (Fin 2) v)) (j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ)), ρ.Good ∧
    (∀ y, j y ∈ π.fin) ∧ (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ Function.Injective j := by
  obtain ⟨ρ, hg, -, hsp⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).fin v
  obtain ⟨ψ, hψ, hne⟩ := (LocalHarmonicAnalysis.flathAll K 2 π).ne
  obtain ⟨j, hjf, hji, hj0⟩ : ∃ j : ρ.Y →ₗ[ℂ] (AdelicGLTwo₄ K → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = rt (finitePlaceEmbeddingGL v g) (j y)) ∧ j ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hne (Submodule.span_induction (p := fun x _ => x = 0) ?_ rfl
      (fun a b _ _ ha hb => by simp [ha, hb]) (fun c a _ ha => by simp [ha]) (hsp hψ))
    rintro x ⟨j, h1, h2, y, rfl⟩
    rw [hc j h1 h2]; rfl
  refine ⟨ρ, j, hg, hjf, hji, LinearMap.ker_eq_bot.1 ?_⟩
  refine (hg.2.2 (LinearMap.ker j) fun h x hx => ?_).resolve_right fun h => hj0 (LinearMap.ker_eq_top.1 h)
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hji, hx]; funext g; rfl
theorem open_of (v : Pl K) (f : G K → ℂ) {W : Set (GL (Fin 2) (Fv K v))} (hW : W ∈ nhds 1)
    (h : ∀ k ∈ W, ∀ g, f (g * jFin v k) = f g) : IsOpen {k | ∀ g, f (g * jFin v k) = f g} := by
  let S : Subgroup (GL (Fin 2) (Fv K v)) :=
    { carrier := {k | ∀ g, f (g * jFin v k) = f g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * jFin v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  exact Subgroup.isOpen_of_mem_nhds S (g := 1) (Filter.mem_of_superset hW h)
theorem no_exp (hA : IsoA) (hB : IsoB) (hD : IsoD) (hS : SanDom) (hL : LocF) (hBd : Bdd) (hR : RamanujanAll K)
    (π : Cusp K (Fin 2)) (hu : π.Unitary) (v : Pl K) {χ₁ χ₂ : (Fv K v)ˣ →* ℂˣ} {t : ℝ} (ht : t < 0)
    (h₁ : ∀ u, ‖(χ₁ u : ℂ)‖ = ‖(u : Fv K v)‖ ^ t) (h₂ : ∀ u, ‖(χ₂ u : ℂ)‖ = ‖(u : Fv K v)‖ ^ (-t))
    (E : AutomorphicRepresentationsGL.Lc.Emb (PS χ₁ χ₂) (π.loc v)) : False := by
  obtain ⟨e, hE⟩ := hA K
  obtain ⟨-, hj, -⟩ := hB K e hE
  obtain ⟨hc, hun, hx, ⟨hf, hr⟩, -⟩ := hL K v
  let _ := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have hr' := hr
  obtain ⟨ρ, J, hg, hjf, hji, hinj⟩ := flath_j π v
  have hloc : π.IsLoc v ρ := by
    obtain ⟨y₀, hy₀⟩ := @exists_ne _ hg.2.1 0
    exact ⟨hg, J, fun h => hy₀ (hinj (by simp [h])), fun y => (hjf y).1, hji⟩
  obtain ⟨T, ti, tm, te⟩ := AutomorphicRepresentationsGL.Lc.emb_iso E (AutomorphicRepresentationsGL.Lc.RIso.symm ((LocalHarmonicAnalysis.locAll.1 K 2 π v).2.2.1 ρ hloc))
  have hϖ : Unif (SymplecticTransfer.unif v) := ((hun _).1).2 (SymplecticTransfer.norm_unif v)
  have hv := ((hun _).2).1 hϖ
  set ϖ := SymplecticTransfer.unif v with hϖd
  have p0 : 0 < ‖(ϖ : Fv K v)‖ := norm_pos_iff.2 ϖ.ne_zero
  have big : 1 < ‖(ϖ : Fv K v)‖ ^ t := Real.one_lt_rpow_of_pos_of_lt_one_of_neg p0 hϖ.1 ht
  have small : ‖(ϖ : Fv K v)‖ ^ (-t) < 1 := Real.rpow_lt_one p0.le hϖ.1 (by linarith)
  have hne : χ₁ ϖ ≠ χ₂ ϖ := fun h => by
    have a := h₁ ϖ
    rw [h, h₂] at a
    linarith
  obtain ⟨y₀, hy₀⟩ := @exists_ne _ hg.2.1 0
  obtain ⟨y, hy0, hn, hU⟩ := eig_gen (PrincipalSeriesHeckeU.UM_completion_of_locF hL K v) hr' hϖ (PrincipalSeriesHeckeU.q_loc hL hr' hϖ) ti tm te hy₀ hne
  have hψ0 : J y ≠ 0 := fun h => hy0 (hinj (by simpa using h))
  have hcb : IsAdelicCuspFormGLTwo (J y) := hBd K π hu _ (hjf y) hψ0
  have hφ : IsCusp fun g => J y (e g) := hD hB hS K e _ hE hcb
  have key : ∀ (u : ρ.Y) k g, J u (e (g * jFin v k)) = J (ρ.π k u) (e g) := fun u k g => by
    rw [hji, map_mul, hj]; rfl
  have hq := hR _ v ϖ (√(Fintype.card (𝓞 K ⧸ v.asIdeal)) * χ₁ ϖ) hφ hv ?_ ?_ ?_
  · rw [hc _ _ hr', norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), h₁] at hq
    have s0 : 0 < √(Ideal.absNorm v.asIdeal : ℝ) := by
      refine Real.sqrt_pos.2 ?_
      rw [← hc _ _ hr']
      have := PrincipalSeriesHeckeU.nonempty_of_reps hr'
      exact_mod_cast Fintype.card_pos
    nlinarith
  · refine open_of v (fun g => J y (e g)) ((hg.1 y).mem_nhds (by simp)) fun k hk g => ?_
    show J y (e (g * jFin v k)) = J y (e g)
    rw [key, show ρ.π k y = y from hk]
  · intro x g
    rw [key, hn _ ((hx _).1.2 x.2)]
  · intro g
    have h := congrArg (fun f => J f (e g)) hU
    simp only [UOp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp only [heckeU, finsum_eq_sum_of_fintype, key]
    exact h
end TemperedRankTwoDichotomy
theorem convF : ConvF := by
  intro hA hB hD hS hL hBd I k _ hR π hu v
  obtain ⟨M, s, -⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_inputs I k (AutomorphicTensorProduct.cf π two_pos) v hu
  refine ⟨M, s, ?_⟩
  have g := BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v
  have d := AutomorphicTensorProduct.isDual_conj_of_unitary (x := WeilDeligneTheory.ptV k v) g (LocalHarmonicAnalysis.Ms.un_of_unitary_of_isLoc hu (LocalHarmonicAnalysis.locAll.1 k _ π v).1)
  rcases TemperedRankTwoDichotomy.tempered_rank_two_dichotomy (x := WeilDeligneTheory.ptV k v) g d s with h | ⟨χ, t, -, ht, h₀, h₁, E⟩
  · exact h
  · exact (TemperedRankTwoDichotomy.no_exp hA hB hD hS hL hBd hR π hu v ht h₀ h₁ E).elim
end GT
end
end
section
open NumberField Matrix Complex
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
namespace PrincipalSeriesExponentVanishing
open AutomorphicRepresentationsGL.CM (RotationGeneratorMatrix rot exp_cont)
variable {K : Type} [Field K] [NumberField K]
theorem par {k κ : ℤ} (h : (-1 : ℂ) ^ k = (-1) ^ κ) : Even (k - κ) := by
  by_contra o
  have := (Int.not_even_iff_odd.1 o).neg_one_zpow (α := ℂ)
  rw [zpow_sub₀ (by norm_num), h, div_self (zpow_ne_zero _ (by norm_num))] at this
  norm_num at this
theorem algRe {x τ : ℝ} (hx : |x| < 1 / 2) {L : ℂ} {m : ℤ} (hL : L = 1 / 4 - ((2 * (x : ℂ) + τ * I) / 2) ^ 2)
    (h : (∃ r : ℝ, 1 / 4 ≤ r ∧ L = r) ∨ ∃ k : ℤ, 2 ≤ k ∧ k ≤ |m| ∧ Even (m - k) ∧ L = k / 2 * (1 - k / 2)) : x = 0 := by
  have e : L = ((1 / 4 - x ^ 2 + τ ^ 2 / 4 : ℝ) : ℂ) + ((-(x * τ) : ℝ) : ℂ) * I := by
    rw [hL]; push_cast; linear_combination (-(τ : ℂ) ^ 2 / 4) * I_sq
  have key : ∀ s : ℝ, L = s → x = 0 ∨ (τ = 0 ∧ 1 / 4 - x ^ 2 = s) := fun s h => by
    rw [e] at h
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at re im
    rcases mul_eq_zero.1 (neg_eq_zero.1 im) with h0 | h0
    · exact Or.inl h0
    · subst h0; exact Or.inr ⟨rfl, by linarith⟩
  have hx2 := abs_lt.1 hx
  have q : x ^ 2 < 1 / 4 := by nlinarith
  rcases h with ⟨r, hr, h⟩ | ⟨k, hk, -, -, h⟩
  · rcases key r h with h0 | ⟨-, h0⟩
    · exact h0
    · have : x ^ 2 ≤ 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg x))
  · rcases key ((k : ℝ) / 2 * (1 - k / 2)) (by rw [h]; push_cast; ring) with h0 | ⟨-, h0⟩
    · exact h0
    · have k2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [sq_nonneg x]
theorem algCo {u₀ u₁ : ℂ} {κ k : ℤ} {t : ℝ} (hp : Even (k - κ)) (hx : |u₀.re| < 1 / 2) (hs : u₀.re + u₁.re = 0)
    (h : (1 / 4 - ((u₀ - u₁ + (κ : ℂ) / 2) / 2) ^ 2 : ℂ) = 1 / 4 - (((k : ℂ) / 2 + t * I) / 2) ^ 2) : u₀.re = 0 := by
  have e : ((u₀ - u₁ + (κ : ℂ) / 2) / 2) ^ 2 = (((k : ℂ) / 2 + t * I) / 2) ^ 2 := by linear_combination -h
  have c1 : (κ : ℂ) / 2 = (((κ : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  have c2 : (k : ℂ) / 2 = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [c1, c2] at e
  obtain ⟨n, hn⟩ := hp
  have hn' : (k : ℝ) - κ = n + n := by exact_mod_cast hn
  have hz : ∃ z : ℤ, 2 * u₀.re = z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 e with e | e
    · have a : u₀ - u₁ + (((κ : ℝ) / 2 : ℝ) : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) + t * I := by linear_combination 2 * e
      have re := congrArg Complex.re a
      simp only [add_re, sub_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, add_zero, sub_self] at re
      exact ⟨n, by linarith⟩
    · have a : u₀ - u₁ + (((κ : ℝ) / 2 : ℝ) : ℂ) = -((((k : ℝ) / 2 : ℝ) : ℂ) + t * I) := by linear_combination 2 * e
      have re := congrArg Complex.re a
      simp only [add_re, sub_re, neg_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, mul_one, add_zero, sub_self] at re
      exact ⟨-κ - n, by push_cast; linarith⟩
  obtain ⟨z, hz⟩ := hz
  have a := abs_lt.1 hx
  have z1 : (z : ℝ) < 1 := by linarith
  have z2 : (-1 : ℝ) < z := by linarith
  have : z = 0 := by
    have : z < 1 := by exact_mod_cast z1
    have : -1 < z := by exact_mod_cast z2
    omega
  subst this
  simpa using hz
theorem hol_T {j : G2 ℂ →* AdelicGLTwo₄ K} {V} {P : Submodule ℂ (G2 ℂ → ℂ)} {T} (gk : IsGK P) (hT : IsGKModuleMap j P V T)
    {f} (hf : f ∈ P) (X : M2 ℂ) :
    lieHol (.id _) X f ∈ P ∧ lieHol j X (T f) = T (lieHol (.id _) X f) := by
  have m1 := (gk f hf).2.2.2 X
  have m2 := (gk f hf).2.2.2 (I • X)
  rw [hol_lin]
  refine ⟨add_mem (P.smul_mem _ m1) (P.smul_mem _ m2), funext fun g => ?_⟩
  have e1 := congrFun (lie_T hT hf X) g
  have e2 := congrFun (lie_T hT hf (I • X)) g
  simp only [lieHol, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2]
  ring
theorem tpR (hB : IsoB) (hD : IsoD) (hS : SanDom) (hBd : Bdd) (hSm : SmT) {e : G K ≃ₜ* AdelicGLTwo₄ K} (he : IsE e)
    (hSel : SelbergReal K) (π : Cusp K (Fin 2)) (hU : π.Unitary) (w : RP K) (φ) (hφ : HasRealParameter (jR w) π.1 φ) :
    ∀ a ∈ φ, a.2 = 0 := by
  obtain ⟨β, a, ε, T, hc, hp, gk, hT, hfin, f, hf, h0⟩ := exR π w
  obtain rfl : φ = Finset.univ.val.map a := ((LocalHarmonicAnalysis.parR_iff π w φ).1 hφ).trans ((LocalHarmonicAnalysis.parR_iff π w _).1 hp).symm
  have ms := (RankinSelbergTheory.Main.ms K 2 π two_pos hU).1 w _ hp
  have cb := hBd K π hU _ (hfin f hf) h0
  have je := (hB K e he).2.2.1 w
  suffices h : ∀ i, (a (β.blk i)).2 = 0 by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨b, rfl⟩ := β.surj i
    exact h b
  by_cases eb : β.blk 0 = β.blk 1
  · have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, eb])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
    · have le := AutomorphicRepresentationsGL.CM.std_le β a ε hf
      rw [RealLieAlgebraWeight.standard_characters_of_discreteBlock eb ha] at le
      have ce := cen_re hT hf (lie_one (cR le)) cb.bdd h0
      simp at ce
      have y0 : y = 0 := by linarith
      refine Fin.forall_fin_two.2 ⟨by rw [ha, y0], by rw [← eb, ha, y0]⟩
  have inj : Function.Injective β.blk := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [eb, Ne.symm eb]
  have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
    have : Fintype.card (β.B (β.blk i)) = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
    rw [hc] at this
    rcases ha : a (β.blk i) with ⟨c | c, y⟩
    · exact ⟨c, y, rfl⟩
    · simp [ha, SymmetricPowerDeduction.RI.dim] at this
  choose c y hy using this
  have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat (y i + (c i).2 * I) := funext fun i => by
    simp only [realInducingCharacter, hy]
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨m, f', hf', h0', hwt⟩ := weightAtPlace gk hT hf g₀
    (cb.cont.comp (continuous_const.mul ((LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w).comp (exp_cont RotationGeneratorMatrix)))) hg
  have cb' := hBd K π hU _ (hfin f' hf') h0'
  have le : f' ∈ principalSeriesKFinite fun i => chR (c i).1.toNat (y i + (c i).2 * I) := ch ▸ AutomorphicRepresentationsGL.CM.std_le β a ε hf'
  have ce := cen_re hT hf' (lie_one (cR le)) cb'.bdd h0'
  simp at ce
  have b0 : |y 0| < 1 / 2 := by
    have := ms _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val (β.blk 0)))
    rwa [hy] at this
  have cas : casimir (lie (jR w)) (T f') =
      (1 / 4 - (((y 0 + (c 0).2 * I) - (y 1 + (c 1).2 * I)) / 2) ^ 2 : ℂ) • T f' := by
    rw [casimir_T LR (lie (jR w)) T _ (fun f hf X => ⟨(gk f hf).2.2.2 X, lie_T hT hf X⟩) hf', RealLieAlgebraWeight.casimir_eq_smul_of_mem_prin le, map_smul]
  have hl := lie_e (⇑e) (map_mul e) (jInf w.1 (ringEquivRealOfIsReal w.2)) (jR w) je (𝕜 := ℝ)
  have sel := hSel (T f' ∘ e) w.1 w.2 m (1 / 4 - (((y 0 + (c 0).2 * I) - (y 1 + (c 1).2 * I)) / 2) ^ 2) (hD hB hS K e _ he cb') (fun g => by
    obtain ⟨Φ, a1, a2⟩ := hSm K π ℝ (jR w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_realPlaceEmbedding₂ w) gk hT f' hf' (e g)
    exact ⟨Φ, a1, fun h => by
      show T f' (e (g * _)) = _
      rw [map_mul, je]; exact a2 h⟩) (fun θ g => by
    show T f' (e (g * _)) = _ * T f' (e g)
    rw [map_mul, je]; exact hwt θ (e g)) (fun g => by
    rw [casimir_comp_of_intertwines (⇑e) _ _ hl, cas]; rfl)
  have y1 : y 1 = -y 0 := by linarith
  have y00 : y 0 = 0 := algRe (τ := (c 0).2 - (c 1).2) b0 (by rw [y1]; push_cast; ring_nf) sel
  refine Fin.forall_fin_two.2 ⟨by rw [hy, y00], by rw [hy, y1, y00, neg_zero]⟩
theorem tpC (hB : IsoB) (hD : IsoD) (hS : SanDom) (hBd : Bdd) (hSm : SmT) (hAC : AlgC) (hAK : AlgK)
    {e : G K ≃ₜ* AdelicGLTwo₄ K} (he : IsE e) (hSel : SelbergComplex K) (π : Cusp K (Fin 2)) (hU : π.Unitary) (w : CP K) (φ)
    (hφ : HasComplexParameter (jC w) π.1 φ) : ∀ a ∈ φ, a.2.re = 0 := by
  obtain ⟨a, T, hp, gk, hT, hfin, f, hf, h0⟩ := exC π w
  obtain rfl : φ = Finset.univ.val.map a := ((LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 hφ).trans ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).1 hp).symm
  have ms := (RankinSelbergTheory.Main.ms K 2 π two_pos hU).2 w _ hp
  have cb := hBd K π hU _ (hfin f hf) h0
  have je := (hB K e he).2.2.2.1 w
  have le := RealLieAlgebraWeight.mem_principalSeries_of_mem_standard a hf
  have ce := cen_re hT hf (lie_one (cC le)) cb.bdd h0
  have cs : (a 0).2.re + (a 1).2.re = 0 := by
    simp at ce
    linarith
  have cas : casimir (lieHol (jC w)) (T f) = (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2 : ℂ) • T f := by
    rw [casimir_T (lieHol (.id _)) (lieHol (jC w)) T _ (fun f hf X => hol_T gk hT hf X) hf, (hAC GT.calc a f hf).1, map_smul]
  have hl := hol_e (⇑e) (map_mul e) (jInf w.1 (ringEquivComplexOfIsComplex w.2)) (jC w) je
  obtain ⟨k, t, h1, h2, -⟩ := hSel (T f ∘ e) w.1 w.2 (1 / 4 - (((a 0).2 - (a 1).2 + ((a 0).1 - (a 1).1 : ℤ) / 2) / 2) ^ 2) (hD hB hS K e _ he cb) (fun g => by
    obtain ⟨Φ, a1, a2⟩ := hSm K π ℂ (jC w) _ T (LocalHarmonicAnalysis.NumberFieldFlath.continuous_complexPlaceEmbedding w) gk hT f hf (e g)
    exact ⟨Φ, a1, fun h => by
      show T f (e (g * _)) = _
      rw [map_mul, je]; exact a2 h⟩) (fun g => by
    rw [casimir_comp_of_intertwines (⇑e) _ _ hl, cas]; rfl)
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have pk : Even (k - ((a 0).1 - (a 1).1)) := by
    refine par ?_
    have m1 : (-1 : G2 ℂ) ∈ UnitaryMaximalCompact ℂ (Fin 2) := Subgroup.subset_closure (by
      show (-1 : G2 ℂ).valᴴ * (-1 : G2 ℂ).val = 1
      rw [show (-1 : G2 ℂ).val = -1 from rfl]; simp)
    have a1 := congrFun ((hT f hf).2.1 _ m1) g₀
    rw [(hAK a).1 f hf, map_smul] at a1
    have a2 := h2 (e.symm g₀)
    have a3 : T f (e (e.symm g₀ * jInf w.1 (ringEquivComplexOfIsComplex w.2) (-1 : G2 ℂ))) =
        (-1) ^ k * T f (e (e.symm g₀)) := a2
    rw [map_mul, je, e.apply_symm_apply] at a3
    have a4 : ((-1 : ℂ) ^ ((a 0).1 - (a 1).1)) * T f g₀ = T f (g₀ * jC w (-1 : G2 ℂ)) := a1
    exact mul_right_cancel₀ hg (a3.symm.trans a4.symm)
  have b0 : |(a 0).2.re| < 1 / 2 := ms _ (Multiset.mem_map_of_mem a (Finset.mem_univ_val 0))
  have z := algCo pk b0 cs h1
  have : ∀ i, (a i).2.re = 0 := Fin.forall_fin_two.2 ⟨z, by linarith⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact this i
end PrincipalSeriesExponentVanishing
theorem convI : ConvI := fun hA hB hD hS hBd hSm hAC hAK K _ _ hR hC π hU => by
  obtain ⟨e, he⟩ := hA K
  exact ⟨fun w φ h => PrincipalSeriesExponentVanishing.tpR hB hD hS hBd hSm he hR π hU w φ h,
    fun w φ h => PrincipalSeriesExponentVanishing.tpC hB hD hS hBd hSm hAC hAK he hC π hU w φ h⟩
end GT
end
end
section
open NumberField IsDedekindDomain Matrix Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open Tr
theorem allRankTwoTempered_of_rank_two_tempered (smf : TotallyRealFunctoriality.SmallExponentRigidity) (sch : SupercuspidalCorrespondenceExists) (k : CharactersWithLocalConditions.Fld) [NumberField k] (c3 : ∀ π : UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π) :
    AllRankTwoTempered k := by
  intro π hu
  have hL := locF
  have auxiliary_property := auxiliary_property
  have scu := supercuspidalHeckeUSmooth_holds
  have nof := noF
  have str := strict
  have uni := uniL
  have T := c3 ⟨⟨2, π⟩, two_pos, hu⟩ rfl
  refine ⟨⟨fun w φ h a ha => ?_, fun w φ h a ha => ?_⟩, fun v ρ hρ => ?_⟩
  · rw [(LocalHarmonicAnalysis.parR_iff π w φ).1 h] at ha; exact T.2.1 w a ha
  · rw [(LocalHarmonicAnalysis.parC_jC_iff_eq π w φ).1 h] at ha; exact T.2.2 w a ha
  have lf := LocalHarmonicAnalysis.locAll.1 k 2 π v
  refine locB_of_RIso (lf.2.2.1 ρ hρ) fun ι _ b ϖ a hb hϖ u => ?_
  have tp : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π two_pos) v := (((smf sch).2 k (AutomorphicTensorProduct.cf π two_pos) v hu).2.1).2 (T.1 v)
  have hq1 : (1 : ℝ) ≤ Fintype.card ι := by
    obtain ⟨i, -⟩ := (hb.2 0 (by simp))
    exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  have hs : 1 ≤ √(Fintype.card ι : ℝ) := Real.one_le_sqrt.2 hq1
  have hst := str hL k v (π.loc v) ι b ϖ a (uni k π v _ hu lf.1) (nof k π v _ lf.1) hb hϖ u
  have hn : ‖(ϖ : Fv k v)‖ = (Fintype.card ι : ℝ)⁻¹ := by
    rw [((hL k v).2.1 ϖ).1.1 hϖ, SymplecticTransfer.qv, (hL k v).1 ι b hb]
  have one : ∀ (χ : (Fv k v)ˣ →* ℂˣ) (t : ℝ), (t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) → (∀ u, ‖(χ u : ℂ)‖ = ‖(u : Fv k v)‖ ^ t) →
      a = √(Fintype.card ι) * χ ϖ → ‖a‖ ≤ √(Fintype.card ι) := fun χ t ht hχ e =>
    bd hq1 ht (by rw [e, norm_mul, hχ, hn]; simp) hst
  rcases dic k π v tp with s | ⟨χ, t, S, ht⟩
  · rw [scu hL k v _ ι b ϖ a lf.1.1.1 s hb hϖ u]; simp
  · rcases auxiliary_property hL k v _ _ _ ι b ϖ a lf.1.1.1 S hb hϖ u with e | e | e
    · rw [e]; simp
    · exact one _ _ (ht 0).1 (ht 0).2 e
    · exact one _ _ (ht 1).1 (ht 1).2 e
theorem equiv0 (smf : TotallyRealFunctoriality.SmallExponentRigidity) (sch : SupercuspidalCorrespondenceExists) (bd : Bdd) (sm : SmT) : Equiv := fun I k _ => by
  refine ⟨fun h π e => ?_, fun h => (ramanujan_and_selberg_of_tempered (allRankTwoTempered_of_rank_two_tempered smf sch k h)).2⟩
  obtain ⟨⟨n, π⟩, hn, hu⟩ := π
  obtain rfl : n = 2 := e
  have a := convI isoA isoB isoD sanDom bd sm algC algK k h.2.1 h.2.2 π hu
  exact ⟨fun v => (((smf sch).2 k (AutomorphicTensorProduct.cf π two_pos) v hu).2.1).1 (convF isoA isoB isoD sanDom locF bd I k h.1 π hu v),
    fun w => a.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl), fun w => a.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl)⟩
end GT
end
end
section
namespace GT
theorem equiv (k : CharactersWithLocalConditions.Fld) [NumberField k] :
    (RamanujanAll k ∧ SelbergReal k ∧ SelbergComplex k) ↔ ∀ π : AutomorphicRepresentationsGL.UC k, π.1.1 = 2 → TotallyRealAndCMFunctoriality.Tempered π :=
  have h := AutomorphicTensorProduct.hasCoh AutomorphicTensorProduct.etCoh
  equiv0 (smfCoh h) (schCoh h) bdd smT (AutomorphicTensorProduct.TensorProductFromCohomology.tensorProduct_hypotheses_of h) k
end GT
end
