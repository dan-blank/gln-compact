import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PotentialAutomorphy
import Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.GaloisCharacters
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
section
open NumberField IsDedekindDomain Matrix Filter Polynomial
open scoped Pointwise Classical
noncomputable section
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
def PotentialAutomorphyRank (n : ℕ) : Prop := ∀ (F : Fld) [NumberField F] (M : Type) [Field M] [NumberField M] (E : Emb M)
  (R : Sys F M n) (μ : Sys F M 1), 0 < n → IsTotallyReal F → R.IsWeaklyCompatibleSystem E → μ.IsWeaklyCompatibleSystem E → μ.S = R.S → (∃ w, ∀ τ, μ.H τ = {w}) →
  (∀ (l : ℕ) [Fact l.Prime] lam, (l : 𝓞 M) ∈ lam.asIdeal → IsTotallyOddPolarized F (gen (R.r l lam)) fun g => (gen (μ.r l lam) g).val 0 0) →
  R.Reg → R.Irr → ∃ (π : FC n) (χ : Hecke π.k) (i : M →+* ℂ), GalOver F π.k ∧ IsTotallyReal π.k ∧ π.π.IsRegularAlgebraic ∧
    IsPolarizedPair₃ π π.k χ ∧ ∀ P hP, (ptk F P hP).v ∉ R.S → ((π.loc P hP).Sph ∧ polyOf (SymmetricPowerDeduction.Loc.sat (π.normalizedTwistParameter P hP)) =
      polyOf (((R.Q (ptk F P hP).v).map i).roots.map (· ^ relativeResidueDegree₂ F π.k P))) ∧ χ.Unr (π.pt P hP).v ∧
      {(χ.loc (π.pt P hP).v (SymplecticTransfer.unif _) : ℂ) * (SymplecticTransfer.qv (π.pt P hP).v : ℂ) ^ (n - 1)} =
        ((μ.Q (ptk F P hP).v).map i).roots.map (· ^ relativeResidueDegree₂ F π.k P)
def AutomorphicLiftLocalDataRank (n : ℕ) : Prop := ∀ (F k : Fld) (l : ℕ) [Fact l.Prime] ι (rb : Rep n (kl l)) (μ : G → Ql l) μb
  (T : Finset (Ideal Zb)) (ρ : Ideal Zb → Rep n (Ol l)), 0 < n → Plus F k → IsCMField k →
  2 * (n + 1) < l → NoZeta l k → (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F k) →
  (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ P' ∈ T, Same F P' P) → IsAlgebraicGaloisCharacter F μ → IsResidualCharacter F μ μb →
  IsCyclotomicPowerModTwoUpToFinite F μ (1 - (n : ℤ)) → (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) →
    Ine P ⊓ Gal F ≤ Gal k ∧ ∀ g ∈ Ine P ⊓ Gal F, μ g = 1) →
  IsHom (Gal k) rb → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, rb g = 1) → IsPolarizedPair k rb μb →
  (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) →
    Unram k P rb ∧ ∀ g ∈ Ine P ⊓ Gal F, μb g = 1) →
  AutBarP F k ι rb μb → Irr (Gal k ⊓ Gal (cyc l)) rb →
  (∀ P ∈ T, IsRep (loc k P) (ρ P) ∧ (∀ g ∈ loc k P, red (ρ P) g = rb g) ∧
    ((l : Zb) ∈ P → PDg k P (ρ P) ∧ RegAt k P (ρ P))) →
  ∃ (π : FC n) (ρ' : Rep n (Ol l)) (s : Rep n (kl l)), π.k = k ∧ IsSemisimplificationOn (Gal k) (red ρ') s ∧ Iso (Gal k) s rb ∧
    IsPolarizedAutomorphicPair F π ι ρ' μ ∧ π.LevelPotentiallyPrimeTo l ∧ (∀ P hP, (∀ P' ∈ T, ¬ Same F P' P) → (π.loc P hP).Sph) ∧
    ∀ P ∈ T, LocalLiftingRing.simB phD n l k P (ρ P) ρ'
end LocalCoefficients
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Finset Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Lift
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {χ : Gal k →* (Ql l)ˣ}
def LA (χ : Gal k →* (Ql l)ˣ) : Prop := ∀ v ∈ PlacesOverPrime₅ k l,
    ∃ (S : Finset (FinitePlaceCompletion v →+* Ql l)) (n : (FinitePlaceCompletion v →+* Ql l) → ℤ) (U : Subgroup (FinitePlaceCompletion v)ˣ), (∀ τ ∈ S, Continuous τ) ∧
      IsOpen (U : Set (FinitePlaceCompletion v)ˣ) ∧ ∀ b ∈ U, (hecke k χ (atF v b) : Ql l) = ∏ τ ∈ S, τ b ^ n τ
theorem alg_l (hc : CFT) (h : Continuous χ) (ht : LA χ) :
    ∃ (S : ∀ v : HeightOneSpectrum (𝓞 k), Finset (FinitePlaceCompletion v →+* Ql l)) (n : ∀ v, (FinitePlaceCompletion v →+* Ql l) → ℤ),
      (∀ v ∈ PlacesOverPrime₅ k l, ∀ τ ∈ S v, Continuous τ) ∧ ∃ c, 0 < c ∧
      ∀ a ∈ IdelesUnitOutside₂ ∅, (hecke k χ a / locallyAlgebraicCharacter S n a) ^ c = 1 := by
  choose! S n U h1 h2 h3 using ht
  choose! m m0 hm using fun v hv => exists_pow_units_mem_of_isOpen (h2 v hv)
  obtain ⟨c, c0, e⟩ := fin_unit hc h
  have hμ := ((hecke' hc weil).spec k _ χ h).1
  refine ⟨S, n, h1, 2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v), by have := prod_pos m0; positivity, fun a ha => ?_⟩
  have := prod_formula (μ := (hecke k χ / locallyAlgebraicCharacter S n) ^ (2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v)))
    ((hμ.div' (continuous_algebraicCharacter h1)).pow _) ∅ (a := a) (by
      rw [MonoidHom.pow_apply, MonoidHom.div_apply, algebraicCharacter_infinite_eq_one, div_one, pow_mul, hecke_sq hc.gr k h, one_pow])
    fun v _ => by
      have hv := mem_completionUnits_iff_valued.2 (mem_idelesUnitOutside₂.1 ha v (by simp))
      rw [MonoidHom.pow_apply]
      by_cases hl : v ∈ PlacesOverPrime₅ k l
      · obtain ⟨d, hd⟩ : m v ∣ 2 * (c * ∏ v ∈ PlacesOverPrime₅ k l, m v) :=
          ((dvd_prod_of_mem m hl).mul_left _).mul_left _
        rw [hd, pow_mul, ← map_pow _ _ (m v), ← map_pow (atF v), MonoidHom.div_apply, div_eq_one.2, one_pow]
        ext; rw [h3 v hl _ (hm v hl _ hv), coe_algebraicCharacter_localIdele, if_pos hl]
      · rw [MonoidHom.div_apply, show locallyAlgebraicCharacter S n (atF v (evI v a)) = 1 from
          Units.ext (by rw [coe_algebraicCharacter_localIdele, if_neg hl]; rfl), div_one, mul_left_comm, pow_mul,
          e v (mt mem_Sl.2 hl) _ hv, one_pow]
  simpa using this
theorem alg_lc (hc : CFT) (h : Continuous χ) (ht : LA χ) :
    ∃ (a : (k →+* Ql l) → ℤ) (c : ℕ), 0 < c ∧ (∀ x ∈ IdelesUnitOutside₂ ∅, (hecke k χ x * ∏ σ, lAt σ x ^ a σ) ^ c = 1) ∧
      ∀ᶠ x in 𝓝 1, hecke k χ x * ∏ σ, lAt σ x ^ a σ = 1 := by
  obtain ⟨S, n, h1, c, c0, e⟩ := Lift.alg_l hc h ht
  have q : ∀ x, hecke k χ x * ∏ σ, lAt σ x ^ (-algN S n σ) = (hecke k χ / locallyAlgebraicCharacter S n) x := fun x => by
    simp [algebraicCharacter_eq_prod_embedding_zpow h1, div_eq_mul_inv]
  refine ⟨fun σ => -algN S n σ, c, c0, fun x hx => by rw [q]; exact e x hx, ?_⟩
  simp only [q]
  exact open_ker (((hecke' hc weil).spec k _ χ h).1.div' (continuous_algebraicCharacter h1)) ((isOpen_idelesUnitOutside ∅).mem_nhds (one_mem _)) c0 e
theorem algHecke (hc : CFT) (ι : Ql l ≃+* ℂ) (h : Continuous χ) (ht : LA χ) :
    ∃ (η : IdeleGroup₄ k →* ℂˣ) (a : (k →+* ℂ) → ℤ), Continuous η ∧ (∀ u, η (principalIdele₄ k u) = 1) ∧
      (∀ x, ι (hecke k χ x * ∏ τ : k →+* ℂ, lAt (ι.symm.toRingHom.comp τ) x ^ a τ : (Ql l)ˣ) =
        (η x * ∏ τ, archimedeanComponentAt τ x ^ a τ : ℂˣ)) ∧
      (∀ x : IdeleGroup₄ k, x.2 = 1 → (∀ w, 0 < (x.1.1 w : ℝ)) → η x = ∏ τ, archimedeanComponentAt τ x ^ (-a τ)) ∧
      (∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∉ v.asIdeal → ∀ b, (η (atF v b) : ℂ) = ι (hecke k χ (atF v b))) ∧
      (∀ (P : Ideal Zb) v hP ho, (l : Zb) ∉ P → ∀ (w : WW k P) (g : Gal k), (g : G) = w →
        (η (atF v (weilReciprocityMap ⟨k, inferInstance, v, P, hP, ho⟩ w)) : ℂ) = ι (χ g)) ∧
      ∃ wt, ∀ τ, a τ + a (ComplexEmbedding.conjugate τ) = wt := by
  obtain ⟨a, c, c0, e1, e2⟩ := Lift.alg_lc hc h ht
  let ε : (k →+* ℂ) ≃ (k →+* Ql l) :=
    ⟨fun τ => ι.symm.toRingHom.comp τ, fun σ => ι.toRingHom.comp σ, fun τ => by ext; simp, fun σ => by ext; simp⟩
  let ν : IdeleGroup₄ k →* ℂˣ := (Units.map ι.toRingHom.toMonoidHom).comp (hecke k χ * ∏ τ, lAt (ε τ) ^ a (ε τ))
  have hν : ∀ x, (ν x : ℂ) = ι (hecke k χ x * ∏ τ, lAt (ε τ) x ^ a (ε τ) : (Ql l)ˣ) := fun x => by simp [ν]
  have hs : ∀ x, ∏ τ, lAt (ε τ) x ^ a (ε τ) = ∏ σ, lAt σ x ^ a σ := fun x => ε.prod_comp fun σ => lAt σ x ^ a σ
  let η : IdeleGroup₄ k →* ℂˣ := ν * ∏ τ, archimedeanComponentAt τ ^ (-a (ε τ))
  have hη : ∀ x, η x = ν x * ∏ τ, archimedeanComponentAt τ x ^ (-a (ε τ)) := fun x => by simp [η]
  have hp := ((hecke' hc weil).spec k _ χ h).2.1
  have pr : ∀ u, (ν (principalIdele₄ k u) : ℂ) = ∏ τ : k →+* ℂ, τ u ^ a (ε τ) := fun u => by
    simp [hν, hp, lAt_principal, ε]
  have off : ∀ v : HeightOneSpectrum (𝓞 k), (l : 𝓞 k) ∉ v.asIdeal → ∀ b,
      (η (atF v b) : ℂ) = ι (hecke k χ (atF v b)) := fun v hv b => by
    simp [hη, hν, iAt_fin _ (localIdele_fst₃ v b), embeddingCharacter_localIdele_eq_one_of_not_mem _ hv]
  refine ⟨η, fun τ => a (ε τ), ?_, fun u => ?_, fun x => ?_, fun ⟨⟨x, z⟩, y⟩ hy hx => ?_, off,
    fun P v hP ho hl w g e => ?_, ?_⟩
  · rw [show ⇑η = _ from funext hη]
    exact (cont_of_ker ν e2 fun x hx => Units.ext (by rw [hν, hs, hx]; simp)).mul
      (continuous_finsetProd _ fun τ _ => (iAt_cont τ).zpow _)
  · ext
    rw [hη, Units.val_mul, pr, Units.coe_prod, ← prod_mul_distrib]
    exact prod_eq_one fun τ _ => by
      rw [Units.val_zpow_eq_zpow_val, archimedeanComponentAt_principal, zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ (by simp))]
  · rw [hη, mul_assoc, ← prod_mul_distrib]; simp [hν, ε]
  · obtain rfl : y = 1 := hy
    obtain ⟨h1, h2⟩ := hecke_inf hc.gr k h
    let i : ({w : InfinitePlace k // w.IsReal} → ℝˣ) →* IdeleGroup₄ k := (MonoidHom.inl _ _).comp (MonoidHom.inl _ _)
    have : hecke k χ ((x, z), 1) = 1 := by
      rw [show (((x, z), 1) : IdeleGroup₄ k) = i x * ((1, z), 1) by simp [i], map_mul, h2, mul_one,
        ← univ_prod_mulSingle x, map_prod, map_prod]
      exact prod_eq_one fun v _ => (h1 v _).1 (hx v)
    rw [hη, show ν ((x, z), 1) = 1 from Units.ext (by simp [hν, this, lAt_inf]), one_mul]
  · rw [off v (mt (mem_over ho).2 hl), loc_rec hc h, ← e, ext1_coe]
  · have := dirichlet_card_mul_add_conjugate_eq_two_mul_sum (fun τ => a (ε τ) * c) fun u => by
      have := congrArg (fun y : (Ql l)ˣ => ι y) (e1 _ (principalIdele_unit_mem_idelesUnitOutside_empty u))
      simp only [← hs, Units.val_pow_eq_pow_val, map_pow, ← hν, pr, ← prod_pow] at this
      simpa [zpow_mul] using this
    obtain ⟨τ₀⟩ : Nonempty (k →+* ℂ) := inferInstance
    refine ⟨a (ε τ₀) + a (ε (ComplexEmbedding.conjugate τ₀)), fun τ => ?_⟩
    have := mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero) ((this τ).trans (this τ₀).symm)
    rw [← add_mul, ← add_mul] at this
    exact mul_right_cancel₀ (by exact_mod_cast c0.ne') this
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
section
variable {K : Type} [Field K] [NumberField K]
theorem jI_eq_atF (v : AdelicSymplecticBasics.Pl K) (b) : localIdeleEmbedding₂ v b = R.atF v b := R.eq_of_isLocalIdeleAtFinitePlace (isConcentratedAt_localIdeleInclusion v b) (R.localIdele_spec _ _)
theorem loc_eq_chi_atF (χ : Hecke K) (v b) : χ.loc v b = χ.χ (R.atF v b) := by rw [Hecke.loc_apply, jI_eq_atF]
theorem loc_ev (χ : Hecke K) (v) : ∀ᶠ b in 𝓝 1, χ.loc v b = 1 := by
  have : Continuous (GeneralLinearGroup.scalar (Fin 1) : (AdelicSymplecticBasics.Fv K v)ˣ → AutomorphicComparison.GLv (Fin 1) v) :=
    Continuous.units_map _ (continuous_matrix fun i j => by
      simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using continuous_id')
  filter_upwards [(this.tendsto' 1 1 (map_one _)).eventually
    (Loc.char_open ((χ.loc v).comp GeneralLinearGroup.det) ((χ.loc_cont v).comp det_cont))] with z hz
  exact Units.ext (by simpa using hz)
theorem tendsto_units_map {𝕜 : Type} [NormedField 𝕜] (f : K →+* 𝕜) {w : ℕ → K} {x : 𝕜ˣ}
    (h : Tendsto (fun n => f (w n)) atTop (𝓝 x)) :
    Tendsto (fun n => Units.map f.toMonoidHom (if e : w n = 0 then 1 else Units.mk0 _ e)) atTop (𝓝 x) := by
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  refine h.congr' ?_
  filter_upwards [h.eventually_ne x.ne_zero] with n hn
  simp [dif_neg (fun e : w n = 0 => hn (by simp [e]))]
theorem tend_w {𝕜 : Type} [NormedField 𝕜] (f : K →+* 𝕜) (b : K) (M : ℕ) :
    (‖(M : 𝕜)‖ < 1 → Tendsto (fun n => f ((1 + b * M ^ n) / (1 + M ^ n))) atTop (𝓝 1)) ∧
    (1 < ‖(M : 𝕜)‖ → Tendsto (fun n => f ((1 + b * M ^ n) / (1 + M ^ n))) atTop (𝓝 (f b))) := by
  simp only [map_div₀, map_add, map_mul, map_one, map_pow, map_natCast]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
    simpa [Pi.div_def] using ((t.const_mul (f b)).const_add 1).div (t.const_add 1) (by simp)
  · have m : (M : 𝕜) ≠ 0 := fun e => by simp [e] at h; linarith
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (M : 𝕜)⁻¹)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    have := (t.add_const (f b)).div (t.add_const 1) (by simp)
    simp only [zero_add, div_one] at this
    refine this.congr fun n => ?_
    have := pow_ne_zero n m
    simp only [Pi.div_apply, inv_pow]
    rw [← mul_div_mul_right _ _ this]; congr 1 <;> field_simp
theorem heckeChar_trivial_of_loc_trivial (ψ : Hecke K) (S : Finset (AdelicSymplecticBasics.Pl K)) (h : ∀ v ∉ S, ∀ b, ψ.loc v b = 1) (x) : ψ.χ x = 1 := by
  have cl : IsClosed (ψ.χ.ker : Set (IdeleGroup₄ K)) := isClosed_singleton.preimage ψ.cont
  have sp : ∀ a : IdeleGroup₄ K, (∀ v ∈ S, ψ.loc v (evI v a) = 1) → ψ.χ a = ψ.χ (a.1, 1) := fun a ha => by
    have : a * (a.1, 1)⁻¹ ∈ ψ.χ.ker := R.mem_of_loc cl (by simpa using (show ψ.χ (1, 1) = 1 from map_one ψ.χ)) fun v => by
      rw [map_mul, map_inv, ideleComponent_infinite_eq_one₂, inv_one, mul_one, MonoidHom.mem_ker, ← loc_eq_chi_atF]
      by_cases hv : v ∈ S
      exacts [ha v hv, h v hv _]
    rwa [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
  let M : ℕ := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal
  have M1 : (1 : ℝ) < M := by
    have : 0 < ∏ v ∈ S, Ideal.absNorm v.asIdeal := Finset.prod_pos fun v _ =>
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
    exact_mod_cast (by omega : 1 < M)
  have c1 : Continuous fun y => ψ.χ (y, 1) := ψ.cont.comp (continuous_id.prodMk continuous_const)
  have e1 : ∀ b : Kˣ, ψ.χ ((principalIdele₂ K b).1, 1) = 1 := fun b => by
    let w : ℕ → K := fun n => (1 + b * M ^ n) / (1 + M ^ n)
    let γ : ℕ → Kˣ := fun n => if e : w n = 0 then 1 else Units.mk0 _ e
    have t : Tendsto (fun n => (principalIdele₂ K (γ n)).1) atTop (𝓝 (principalIdele₂ K b).1) :=
      (tendsto_pi_nhds.2 fun v => tendsto_units_map (reE v) ((tend_w _ _ M).2 (by simpa using M1))).prodMk_nhds
        (tendsto_pi_nhds.2 fun v => tendsto_units_map (coE v) ((tend_w _ _ M).2 (by simpa using M1)))
    refine tendsto_nhds_unique ((c1.tendsto _).comp t) (tendsto_const_nhds.congr' ?_)
    filter_upwards [(eventually_all_finset S).2 fun v hv => (tendsto_units_map (algebraMap K (F.FinitePlaceCompletion v)) (x := 1) (w := w)
      ((tend_w _ _ M).1 (by
        rw [Valued.toNormedField.norm_lt_one_iff, ← map_natCast (algebraMap K _), F.val_alg,
          ← map_natCast (algebraMap (𝓞 K) K), HeightOneSpectrum.valuation_lt_one_iff_mem]
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun v : AdelicSymplecticBasics.Pl K => Ideal.absNorm v.asIdeal) hv
        simp only [M, hc]; push_cast
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _))))).eventually
          (loc_ev ψ v)] with n hn
    exact (ψ.triv (γ n)).symm.trans (sp _ hn)
  have e2 : ∀ y, ψ.χ (y, 1) = 1 := fun y => by
    have c2 : Continuous fun g : (RP K → GL (Fin 1) ℝ) × (CP K → GL (Fin 1) ℂ) => ψ.χ ((adelicDet (g, 1)).1, 1) :=
      c1.comp (continuous_fst.comp (continuous_adelicDet.comp (continuous_id.prodMk continuous_const)))
    have := dense_GL.induction_on (p := fun g => ψ.χ ((adelicDet (g, 1)).1, 1) = 1) (scA (ι := Fin 1) (y, 1)).1
      (isClosed_eq c2 continuous_const) fun γ => by
        rw [← e1 γ.det, ← adelicDet_rational]; rfl
    exact (congrArg (fun z => ψ.χ (z, 1)) (congrArg Prod.fst (adelicDet_adelicScalar_fin_one (y, 1)))).symm.trans this
  obtain ⟨u, hu, -⟩ := ClassFieldsTheory.B.approx x S (fun v => {b | ψ.loc v b = 1}) (loc_ev ψ)
  have := (sp _ hu).trans (e2 _)
  rwa [map_mul, map_inv, show ψ.χ (WeilDeligneTheory.principalIdele₄ K u) = 1 from ψ.triv u, inv_one, mul_one] at this
theorem mul_loc (a b : Hecke K) (v x) : (a.mul b).loc v x = a.loc v x * b.loc v x := by
  simp only [Hecke.loc_apply]; rfl
theorem pow_loc (a : Hecke K) (n : ℤ) (v x) : (a.pow n).loc v x = a.loc v x ^ n := by
  simp only [Hecke.loc_apply]; rfl
theorem heckeChar_eq_of_loc_eq {a b : Hecke K} (S : Finset (AdelicSymplecticBasics.Pl K)) (h : ∀ v ∉ S, ∀ x, a.loc v x = b.loc v x) : a = b :=
  Hecke.ext' fun x => congrArg Units.val (by
    have := heckeChar_trivial_of_loc_trivial (a.mul (b.pow (-1))) S (fun v hv x => by simp [mul_loc, pow_loc, h v hv]) x
    simpa [Hecke.mul, Hecke.pow, mul_inv_eq_one] using this)
theorem cusp_dual (a : Hecke K) : a.cusp.dual = (a.pow (-1)).cusp := Subtype.ext (by
  rw [Cusp.dual_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [LinearMap.funLeft_apply, adelicDet_adelicOuterInvolution, Hecke.pow])
theorem cusp_conj_eq_hcj_cusp (a : Hecke K) (σ : K ≃+* K) : a.cusp.cj σ = (PotentialAutomorphyCyclicTowers.hcj a σ).cusp := Subtype.ext (by
  rw [ArthurClozelStrongLifting.cusp_conj_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [LinearMap.funLeft_apply, adelicDet_adelicTransport, PotentialAutomorphyCyclicTowers.heckeConj_apply])
theorem loc_iso (a : Hecke K) (v) :
    IsIsomorphicRep (twC (AutomorphicRepresentationsGL.triv _) ((a.loc v).comp GeneralLinearGroup.det)) (a.cusp.loc v) :=
  (LocalCoefficients.locF_holds _ _ _ _).2.2.1 _ (a.isLoc v)
theorem loc_act (a : Hecke K) (v g y) : (a.cusp.loc v).π g y = (a.loc v g.det : ℂ) • y := by
  obtain ⟨e, he⟩ := loc_iso a v
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← he, ← map_smul]; rfl
theorem loc_ne (a : Hecke K) (v) : ∃ y : (a.cusp.loc v).Y, y ≠ 0 :=
  @exists_ne _ (LocalCoefficients.locF_holds _ _ a.cusp v).1.1.2.1 0
theorem sph_of {a : Hecke K} {v} (h : a.Unr v) : (a.cusp.loc v).Sph := by
  obtain ⟨y, hy⟩ := loc_ne a v
  refine ⟨y, hy, fun g hg => ?_⟩
  rw [loc_act, h (GeneralLinearGroup.det g) (SymplecticTransfer.norm_det_integralGLSubgroup hg), Units.val_one, one_smul]
end
theorem parT_cusp_eq_parQ (S : SupercuspidalCorrespondenceExists) {k : Fld} [NumberField k] (a : Hecke k) (P hP) :
    FC.normalizedTwistParameter ⟨k, inferInstance, a.cusp⟩ P hP = parameterOfQuasicharacter (ptk k P hP) (a.loc _) := by
  refine Eq.trans ?_ (Hecke.par_cusp LocalCoefficients.locF_holds (LocalCoefficients.ht S) (ptk k P hP) a)
  refine (((LocalCoefficients.recs S).1 (ptk k P hP)).iso _ _ (.refl _) _ ((a.cusp.loc _).tw ((1 - ((1 : ℕ) : ℂ)) / 2))
    (LocalCoefficients.locF_holds _ _ a.cusp _).1.1 ⟨.refl _ _, fun g y => ?_⟩).symm
  simp [AutomorphicComparison.Rp.tw, reidx]
  rfl
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k L : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
def uH (h : IsChr (Gal k) ν) : Gal k →* (Ql l)ˣ :=
  MonoidHom.toHomUnits ⟨⟨fun g => ν g, h.2.1⟩, fun a b => h.1 _ a.2 _ b.2⟩
theorem coe_uH_apply (h : IsChr (Gal k) ν) (g) : (uH h g : Ql l) = ν g := rfl
theorem continuous_uH (h : IsChr (Gal k) ν) : Continuous (uH h) :=
  R.cont_units (continuousOn_iff_continuous_restrict.1 h.2.2)
theorem chr_ne (h : IsChr (Gal k) ν) {g} (hg : g ∈ Gal k) : ν g ≠ 0 := (uH h ⟨g, hg⟩).ne_zero
theorem archimedeanComponentAt_eq_embedding {K : Type} [Field K] [NumberField K] (τ : K →+* ℂ) (x) : R.archimedeanComponentAt τ x = embeddingComponent x τ := by
  unfold R.archimedeanComponentAt embeddingComponent embeddingCases
  by_cases h : (InfinitePlace.mk τ).IsReal
  · rw [dif_pos h, dif_pos h]; rfl
  · rw [dif_neg h, dif_neg h]
    by_cases e : τ = (InfinitePlace.mk τ).embedding
    · rw [if_pos e, if_pos e.symm]; rfl
    · rw [if_neg e, if_neg (Ne.symm e)]; rfl
theorem inf_eq_pz_parE {K : Type} [Field K] [NumberField K] {n} (π : Cusp K (Fin n)) (τ) : π.inf τ = pz (π.parameterAtEmbedding τ) := by
  unfold Cusp.inf Cusp.parameterAtEmbedding
  split_ifs
  · rfl
  · rfl
  · simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
theorem zpow_mul_uC_zpow_eq_chC (p q : ℤ) (y : ℂˣ) : ((y ^ p * uC y ^ q : ℂˣ) : ℂ) = chC (p - q) (((p : ℂ) + q) / 2) y := by
  have y0 := y.ne_zero
  have n0 : (‖(y : ℂ)‖ : ℂ) ≠ 0 := by simpa using y0
  rw [chC, mul_div_cancel₀ _ two_ne_zero, ← Int.cast_add, Complex.cpow_intCast]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, unitsConj_val]
  rw [show (starRingEnd ℂ) y = ‖(y : ℂ)‖ * ‖(y : ℂ)‖ / y by rw [eq_div_iff y0, ← sq, ← Complex.conj_mul']]
  simp only [div_zpow, mul_zpow, zpow_sub₀ y0, zpow_sub₀ n0, zpow_add₀ n0]
  have := zpow_ne_zero p n0; have := zpow_ne_zero q n0; have := zpow_ne_zero q y0
  field_simp
theorem ite_one_zpow {A : Type} [Group A] (p : Prop) [Decidable p] (x : A) (n : ℤ) :
    (if p then x else 1) ^ n = if p then x ^ n else 1 := by split_ifs <;> simp
theorem wt_of {K : Type} [Field K] [NumberField K] {η : Hecke K} {a : (K →+* ℂ) → ℤ}
    (h : ∀ x : IdeleGroup₄ K, x.2 = 1 → (∀ w, 0 < (x.1.1 w : ℝ)) → η.χ x = ∏ τ, R.archimedeanComponentAt τ x ^ (-a τ)) :
    η.cusp.Wt fun τ _ => a τ := fun φ => ⟨antitone_const, by
  rw [inf_eq_pz_parE, η.embeddingParam_cusp_eq LocalCoefficients.locInf φ (-a φ - -a (conjugation₂ φ)) ((((-a φ : ℤ) : ℂ) + (-a (conjugation₂ φ) : ℤ)) / 2) fun z => ?_]
  rotate_left
  · rw [← zpow_mul_uC_zpow_eq_chC (-a φ) (-a (conjugation₂ φ)), h _ (iE_snd_eq_one φ z) fun w => ?_]
    · simp only [archimedeanComponentAt_eq_embedding, embeddingComponent_iE, mul_zpow, Finset.prod_mul_distrib, ite_one_zpow,
        Finset.prod_ite_eq', Finset.mem_univ, if_true]
    · rcases emb_tri φ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
      · rw [iE, embeddingCases_real]
        by_cases e : w = w'
        · subst e; simp [iR]
        · simp [iR, e]
      · rw [iE, embeddingCases_complex]; simp [iC]
      · rw [iE, embeddingCases_conj]; simp [iC]
  · simp [pz, rhoB]; ring⟩
structure IsAlgebraicHeckeCharOf (ι : Ql l ≃+* ℂ) (ν : G → Ql l) (η : Hecke k) (a : (k →+* ℂ) → ℤ) : Prop where
  rc : IsGaloisCharacterOfHecke ι η ν
  wt : η.cusp.Wt fun τ _ => a τ
  sgn : ∀ (v : RP k) c, IsConjAt k v.1 c → (η.re v (-1) : ℂ) = ι (ν c) * (-1) ^ a v.1.embedding
  pureWeight : ∃ w, ∀ τ, a τ + a (ComplexEmbedding.conjugate τ) = w
  lp : ∀ P hP (w : (ptk k P hP).W), (η.loc _ (weilReciprocityMap (ptk k P hP) w) : ℂ) = ι (ν w * ∏ τ : k →+* ℂ,
    (R.lAt (ι.symm.toRingHom.comp τ) (R.atF _ (weilReciprocityMap (ptk k P hP) w)) : Ql l) ^ a τ)
theorem exists_algebraicHeckeChar (ι : Ql l ≃+* ℂ) (h : IsChr (Gal k) ν) (ht : LA (uH h)) : ∃ (η : Hecke k) (a : _), IsAlgebraicHeckeCharOf ι ν η a := by
  obtain ⟨η, a, h1, h2, h0, h3, -, h4, h5⟩ := algHecke ClassFieldsTheory.classFieldTheory_of_reciprocity ι (continuous_uH h) ht
  refine ⟨⟨η, h1, h2⟩, a, ⟨h, fun P hP hl w => ?_⟩, wt_of h3, fun v c hc => ?_, h5, fun P hP w => ?_⟩
  · rw [loc_eq_chi_atF]; exact (h4 P _ hP _ hl w ⟨w, ((weil.le (ptk k P hP)).2 w.2).2⟩ rfl).symm
  · have := h0 (iR v (-1))
    rw [show hecke k (uH h) (iR v (-1)) = _ from
      ((hecke_inf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr k (continuous_uH h)).1 v (-1)).2 (by simp) ⟨c, conjAt_mem v.2 hc⟩ hc] at this
    simp only [iR, R.lAt_inf, _root_.one_zpow, Finset.prod_const_one, mul_one, coe_uH_apply] at this
    simp only [archimedeanComponentAt_eq_embedding] at this
    rw [this, show ((Pi.mulSingle v (-1), 1), 1) = iR v (-1) from rfl]
    simp only [embeddingComponent_iR, ite_one_zpow, Finset.prod_ite_eq', Finset.mem_univ, if_true]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, coe_uR, Units.val_neg, Units.val_one]
    push_cast
    rw [mul_assoc, ← mul_zpow]; simp; rfl
  · have := h0 (R.atF _ (weilReciprocityMap (ptk k P hP) w))
    rw [show hecke k (uH h) (R.atF _ (weilReciprocityMap (ptk k P hP) w)) = _ from R.loc_rec ClassFieldsTheory.classFieldTheory_of_reciprocity (continuous_uH h) _ P hP _ w,
      R.ext1_mem _ ((weil.le (ptk k P hP)).2 w.2).2] at this
    simp only [R.iAt_fin _ (R.localIdele_fst₃ _ _), _root_.one_zpow, Finset.prod_const_one, mul_one] at this
    rw [loc_eq_chi_atF]
    exact this.symm.trans (by simp [coe_uH_apply])
def c1 {A : Type} [CommRing A] (R : Rep 1 A) (g : G) : A := (R g).val 0 0
theorem c1_ext {A : Type} [CommRing A] {a b : GL (Fin 1) A} (h : a.val 0 0 = b.val 0 0) : a = b :=
  Units.ext (Matrix.ext fun i j => by rwa [Subsingleton.elim i 0, Subsingleton.elim j 0])
theorem c1_chr {H : Subgroup G} {R : Rep 1 (Ol l)} (h : IsRep H R) : IsChr H (c1 (gen R)) := by
  have m := (isRep_genericFibre h).1
  refine ⟨fun a ha b hb => by simp [c1, m a ha b hb, mul_apply], ?_,
    (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h.2⟩
  have := m 1 (one_mem _) 1 (one_mem _)
  rw [mul_one, left_eq_mul] at this
  simp [c1, this]
def HodgeTateCharacter (k : Fld) (ν : G → Ql l) : Prop := ∃ r : Rep 1 (Ql l), (∀ g ∈ Gal k, c1 r g = ν g) ∧ PadicHodge.isHodgeTateAboveEll k r
theorem HodgeTateCharacter.la (h : IsChr (Gal k) ν) (t : HodgeTateCharacter k ν) : LA (uH h) := by
  obtain ⟨r, e, t⟩ := t
  refine R.loc_alg ClassFieldsTheory.classFieldTheory_of_reciprocity (ClassFieldsTheory.locAlg ClassFieldsTheory.classFieldTheory_of_reciprocity) (PadicHodge.trans l) (continuous_uH h) fun j => ?_
  exact ((PadicHodge.local_properties_restrict_iso (PadicHodge.local_admissibility_laws l) (t j).1.1 le_rfl (X := 1) fun g a => c1_ext (by
    simpa [TensorProductLifting.diagonalCharacters_val₂, R.ext1_mem (uH h) (show PadicHodge.res j g ∈ Gal k from a), coe_uH_apply, c1] using (e _ a).symm)).2.2.2.1 (t j)).1
theorem hodgeTateCharacter_of_deRham {R : Rep 1 (Ol l)} (h : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ M, PadicHodge.deRhamWithHodgeTateWeights 1 l k P R M) :
    HodgeTateCharacter k (c1 (gen R)) := ⟨gen R, fun _ _ => rfl, fun j => by
  obtain ⟨P, p⟩ := PadicHodge.exists_P j
  obtain ⟨M, d⟩ := h P p.max (LarsenPink.Ind.mem p)
  have a := (d.2 j p).1
  rw [show PadicHodge.localGaloisComap j k P = (Gal k).comap (PadicHodge.res j) from Subgroup.ext fun _ => LarsenPink.mem_localGaloisSubgroup_iff p] at a
  exact (PadicHodge.local_admissibility_laws l).hodgeTateOfDeRham _ _ _ a⟩
theorem rc_unr {η : Hecke k} (h : IsGaloisCharacterOfHecke ι η ν) {P hP} (hl : (l : Zb) ∉ P) (u : ∀ g ∈ Ine P ⊓ Gal k, ν g = 1) :
    η.Unr (ptk k P hP).v := fun b hb => by
  obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptk k P hP) b
  have := SymplecticTransfer.norm_of_val _ (LocalCoefficients.wlf.rc.val (ptk k P hP) w)
  rw [hb, eq_comm, zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ _).le (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
  refine Units.ext ((h.2 P hP hl w).symm.trans ?_)
  rw [u _ ((weil.ker _ _ w.2).1.1 this)]; simp
theorem isNormLift_heckeCharacter {F : Fld} [NumberField F] (le : F ≤ k) (χ : Hecke F) :
    letI := (incl le).toAlgebra; IsNormPullback χ (χ.nm k) := fun P hP a b e => by
  let _ := (incl le).toAlgebra
  have L : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨le, rfl⟩
  have o : (ptk k P hP).v ∈ placesOver₃ (K := F) k (ptk F P hP).v := mem_placesOver_iff₃.2 (WeilDeligneTheory.F.liesOver_inclusion_of_le L)
  obtain ⟨f, hf⟩ := exists_completion_hom_of_mem_plOv o
  rw [χ.hecke_norm_local o]
  congr 1
  refine Units.ext (Eq.trans ?_ e.symm)
  rw [WeilDeligneTheory.F.localNorm_eq₂ (x := ptk F P hP) (y := ptk k P hP) le hf, localNorm_eq hf]; rfl
theorem HeckeCharacterNormLift.rc {F : Fld} [NumberField F] (le : F ≤ k) {χ : Hecke F} {χ' : Hecke k} (n : IsNormPullback χ χ') (h : IsGaloisCharacterOfHecke ι χ μ) :
    IsGaloisCharacterOfHecke ι χ' μ := ⟨⟨fun a ha b hb => h.1.1 a (gal_anti le ha) b (gal_anti le hb), h.1.2.1, h.1.2.2.mono (gal_anti le)⟩,
  fun P hP hl w => by
    have L : (ptk F P hP).IsLocalExtension (ptk k P hP) := ⟨le, rfl⟩
    have m := (weil.sub _ _ L).1.le w.2
    rw [n P hP _ _ (LocalCoefficients.wlf.rc.norm _ _ L ⟨w, m.1⟩ w rfl)]
    exact h.2 P hP hl ⟨w, m.1⟩⟩
theorem rc_inj {a b : Hecke k} (h : IsGaloisCharacterOfHecke ι a ν) (h' : IsGaloisCharacterOfHecke ι b μ) (e : ∀ g ∈ Gal k, ν g = μ g) : a = b :=
  heckeChar_eq_of_loc_eq (R.PlacesOverPrime₅ k l) fun v hv x => by
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain rfl : v = (ptk k P hP).v := HeightOneSpectrum.ext ho.symm
    obtain ⟨w, rfl⟩ := LocalCoefficients.wlf.rc.surj (ptk k P hP) x
    have hl : (l : Zb) ∉ P := fun c => hv (R.mem_Sl.2 ((R.mem_over ho).1 c))
    refine Units.ext ?_
    rw [← h.2 P hP hl, ← h'.2 P hP hl, e _ ((weil.le (ptk k P hP)).2 w.2).2]
theorem rc_mul {a b : Hecke k} (h : IsGaloisCharacterOfHecke ι a ν) (h' : IsGaloisCharacterOfHecke ι b μ) : IsGaloisCharacterOfHecke ι (a.mul b) (fun g => ν g * μ g) :=
  ⟨⟨fun x hx y hy => by simp only [h.1.1 x hx y hy, h'.1.1 x hx y hy]; ring, by simp [h.1.2.1, h'.1.2.1],
    h.1.2.2.mul h'.1.2.2⟩, fun P hP hl w => by simp [mul_loc, h.2 P hP hl, h'.2 P hP hl]⟩
theorem cjI_jI_of_eq_plE {K : Type} [Field K] [NumberField K] (σ : K ≃+* K) {v w : AdelicSymplecticBasics.Pl K} (h : v = plE σ w)
    {f : F.FinitePlaceCompletion v →+* F.FinitePlaceCompletion w} (hf : F.Ex σ.toRingHom f) (b) : cjI σ (localIdeleEmbedding₂ v b) = localIdeleEmbedding₂ w (A.un f b) := by
  subst h
  obtain rfl : f = (completionTransportEquiv σ w).toRingHom := hf.uniq ⟨continuous_completionTransportEquiv w, completionTransportEquiv_toV w⟩
  refine Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) (Units.ext (ext_ev fun u => ?_))
  show ev u (afH σ (upd _ 1 _)) = ev u (upd _ 1 _)
  rw [ev_finiteAdeleTransport]
  by_cases e : u = w
  · subst e; rw [ev_update_self, ev_update_self]; rfl
  · rw [ev_update_ne e, ev_update_ne ((plE σ).injective.ne e), map_one, map_one, map_one]
theorem isRC_conj {η : Hecke k} (h : IsGaloisCharacterOfHecke ι η ν) {s : G} {σ : k ≃+* k} (e : ∀ a, (σ a : Qb) = s a)
    (n : ∀ g ∈ Gal k, s * g * s⁻¹ ∈ Gal k) : IsGaloisCharacterOfHecke ι (PotentialAutomorphyCyclicTowers.hcj η σ) fun g => ν (s * g * s⁻¹) :=
  ⟨⟨fun x hx y hy => by rw [← h.1.1 _ (n x hx) _ (n y hy)]; congr 1; group, by simp [h.1.2.1],
    h.1.2.2.comp (by fun_prop) n⟩, fun P hP hl w => by
    have hQ : (s • P).IsMaximal := LocalLiftingRing.smul_max s hP
    obtain ⟨f, t⟩ := A.exists_localTransport (x := ptk k P hP) (x' := ptk k _ hQ) (σ := σ) e rfl
    obtain ⟨w', e1, e2⟩ := t.rc ClassFieldsTheory.classFieldTheory_of_reciprocity w
    have := h.2 _ hQ (by
      rwa [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        show s⁻¹ • (l : Zb) = l from map_natCast (MulSemiringAction.toRingHom G Zb s⁻¹) l]) w'
    rw [e1, e2] at this
    rw [this, Hecke.loc_apply, Hecke.loc_apply, PotentialAutomorphyCyclicTowers.heckeConj_apply,
      cjI_jI_of_eq_plE σ (Over.eq fun a => (Ideal.ext_iff.1 t.ov a).symm) t.ex]
    rfl⟩
theorem rc_inv {η : Hecke k} (h : IsGaloisCharacterOfHecke ι η ν) : IsGaloisCharacterOfHecke ι (η.pow (-1)) fun g => (ν g)⁻¹ :=
  ⟨⟨fun x hx y hy => by simp only [h.1.1 x hx y hy, mul_inv], by simp [h.1.2.1],
    h.1.2.2.inv₀ fun _ hg => chr_ne h.1 hg⟩, fun P hP hl w => by simp [pow_loc, h.2 P hP hl]⟩
abbrev fc (η : Hecke k) : FC 1 := ⟨k, inferInstance, η.cusp⟩
theorem polA0_of_isRC {F : Fld} [NumberField F] (p : Plus F k) {η : Hecke k} {χ : Hecke F} (h : IsGaloisCharacterOfHecke ι η ν) (h' : IsGaloisCharacterOfHecke ι χ μ)
    {c} (hc : IsCx c) (e : ∀ g ∈ Gal k, ν g * ν (c * g * c) = μ g) (s : ∀ v v', χ.re v (-1) = χ.re v' (-1)) :
    IsConjugateDualPair (fc η) F χ := by
  have n := isNormLift_heckeCharacter (P.le p) χ
  refine ⟨p, s, _, n, ?_⟩
  rw [cusp_dual, Hecke.cusp_tw]
  have r := rc_mul (rc_inv h) (HeckeCharacterNormLift.rc (P.le p) n h')
  have ci := inv_eq_of_mul_eq_one_right (complexConjugation_sq hc)
  suffices (fc η).cc = _ from this ▸ ⟨.refl _ _, fun _ _ _ h => h⟩
  unfold FC.cc
  split_ifs with cm
  · rw [cusp_conj_eq_hcj_cusp]
    exact congrArg _ (rc_inj (isRC_conj h (cc_eq hc) fun g hg => ci.symm ▸ P.conj_mul_conj_mem_gal p hc hg) r fun g hg => by
      rw [← e g hg, ci, inv_mul_cancel_left₀ (chr_ne h.1 hg)])
  · have m : c ∈ Gal k := P.eq p (p.2.1.resolve_right cm) ▸ P.cx p hc
    exact congrArg Hecke.cusp (rc_inj h r fun g hg => by
      rw [← e g hg, inv_mul_cancel_left₀ (chr_ne h.1 hg), h.1.1 _ (mul_mem m hg) _ m, h.1.1 _ m _ hg, mul_right_comm,
        ← h.1.1 _ m _ m, complexConjugation_sq hc, h.1.2.1, one_mul])
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
section
variable {K : Type} [Field K] [NumberField K] {a b : Hecke K} {v : AdelicSymplecticBasics.Pl K}
theorem unr_eq (h : a.Unr v) {x y : (AdelicSymplecticBasics.Fv K v)ˣ} (e : ‖x.val‖ = ‖y.val‖) : a.loc v x = a.loc v y := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
  exact h _ (by simp [e])
theorem loc_eq (h : a.Unr v) (h' : b.Unr v) (e : a.loc v (SymplecticTransfer.unif v) = b.loc v (SymplecticTransfer.unif v)) (x) :
    a.loc v x = b.loc v x := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ‖x.val‖ = ‖(SymplecticTransfer.unif v ^ n).val‖ :=
    ⟨-WithZero.log (Valued.v x.val), by
      rw [SymplecticTransfer.norm_unif_zpow, neg_neg, SymplecticTransfer.norm_of_val v (WithZero.exp_log (by simp)).symm]⟩
  rw [unr_eq h hn, unr_eq h' hn, map_zpow, map_zpow, e]
end
theorem norm_phi (x : Pt) : ‖(weilReciprocityMap x ⟨_, (weil.phi x).1⟩).val‖ = ‖(SymplecticTransfer.unif x.v).val‖ := by
  rw [SymplecticTransfer.norm_of_val _ (LocalCoefficients.wlf.rc.val x _), SymplecticTransfer.norm_unif]
  simp [(weil.phi x).2.1]
variable {M : Type} [Field M] [NumberField M] {E : Emb M} {R : Sys k M 1}
theorem ex_lam (M : Type) [Field M] [NumberField M] (l : ℕ) [Fact l.Prime] :
    ∃ lam : HeightOneSpectrum (𝓞 M), (l : 𝓞 M) ∈ lam.asIdeal :=
  (R.exists_place (IsAlgClosed.lift (R := ℚ) (S := M) (M := Ql l)).toRingHom).imp fun _ h =>
    (h _).2 (by simpa using R.norm_l_lt)
theorem sys_loc (w : R.IsWeaklyCompatibleSystem E) {lam} (hl : (l : 𝓞 M) ∈ lam.asIdeal) {i : M →+* ℂ} (e : ∀ a, ι (E.e l lam a) = i a)
    {η : Hecke k} (h : IsGaloisCharacterOfHecke ι η (c1 (gen (R.r l lam)))) (P hP) (s : (ptk k P hP).v ∉ R.S) (n : (l : Zb) ∉ P) :
    η.Unr (ptk k P hP).v ∧ ((R.Q (ptk k P hP).v).map i).roots = {(η.loc (ptk k P hP).v (SymplecticTransfer.unif _) : ℂ)} := by
  obtain ⟨u, f⟩ := w.ne l lam hl P hP s n
  have u := rc_unr h (hP := hP) n fun g hg => by simp [c1, u g hg]
  refine ⟨u, ?_⟩
  have p := weil.phi (ptk k P hP)
  have f := f (Phi k P)⁻¹ (frob_Phi k P)
  rw [← unr_eq u (norm_phi _), ← h.2 P hP n, show i = ι.toRingHom.comp (E.e l lam) from RingHom.ext fun a => (e a).symm,
    ← Polynomial.map_map, ← f, inv_inv]
  simp [charpoly, c1]; rfl
theorem sys1 (w : R.IsWeaklyCompatibleSystem E) (i : M →+* ℂ) : ∃ η : Hecke k, η.cusp.IsRegularAlgebraic ∧
    (∀ (l : ℕ) [Fact l.Prime] lam (ι : Ql l ≃+* ℂ), (l : 𝓞 M) ∈ lam.asIdeal → (∀ a, ι (E.e l lam a) = i a) →
      IsGaloisCharacterOfHecke ι η (c1 (gen (R.r l lam)))) ∧ ∀ P hP, (ptk k P hP).v ∉ R.S → η.Unr (ptk k P hP).v ∧
      ((R.Q (ptk k P hP).v).map i).roots = {(η.loc (ptk k P hP).v (SymplecticTransfer.unif _) : ℂ)} := by
  have ex : ∀ (l : ℕ) [Fact l.Prime] lam (ι : Ql l ≃+* ℂ), (l : 𝓞 M) ∈ lam.asIdeal →
      ∃ (η : Hecke k) (a : _), IsAlgebraicHeckeCharOf ι (c1 (gen (R.r l lam))) η a := fun l _ lam ι hl =>
    exists_algebraicHeckeChar ι (c1_chr (w.rep l lam hl).1) ((hodgeTateCharacter_of_deRham fun P hP h => (w.dR l lam hl P hP h).1).la _)
  have io : ∀ (l : ℕ) [Fact l.Prime], ∃ lam, ∃ ι : Ql l ≃+* ℂ, (l : 𝓞 M) ∈ lam.asIdeal ∧ ∀ a, ι (E.e l lam a) = i a :=
    fun l _ => by
      obtain ⟨lam, h⟩ := ex_lam M l
      obtain ⟨ι, e⟩ := LB.ex_iota l (E.e l lam) i
      exact ⟨lam, ι, h, fun a => by rw [← e]; simp⟩
  obtain ⟨l₀, ι₀, h₀, e₀⟩ := io 2
  obtain ⟨η, a, A⟩ := ex 2 l₀ ι₀ h₀
  have all : ∀ (l : ℕ) [Fact l.Prime] lam (ι : Ql l ≃+* ℂ), (l : 𝓞 M) ∈ lam.asIdeal → (∀ a, ι (E.e l lam a) = i a) →
      IsGaloisCharacterOfHecke ι η (c1 (gen (R.r l lam))) := fun l _ lam ι hl e => by
    obtain ⟨η', _, A'⟩ := ex l lam ι hl
    refine (heckeChar_eq_of_loc_eq (a := η') (b := η) (R.S ∪ (WeilDeligneTheory.R.PlacesOverPrime₅ k l ∪ WeilDeligneTheory.R.PlacesOverPrime₅ k 2)) fun v hv => ?_) ▸ A'.rc
    simp only [Finset.mem_union, not_or, WeilDeligneTheory.R.mem_Sl] at hv
    obtain ⟨P, hP, ho⟩ := exists_over k v
    obtain rfl : v = (ptk k P hP).v := HeightOneSpectrum.ext ho.symm
    obtain ⟨u, f⟩ := sys_loc w h₀ e₀ A.rc P hP hv.1 (mt (WeilDeligneTheory.R.mem_over ho).1 hv.2.2)
    obtain ⟨u', f'⟩ := sys_loc w hl e A'.rc P hP hv.1 (mt (WeilDeligneTheory.R.mem_over ho).1 hv.2.1)
    exact loc_eq u' u (Units.ext (Multiset.singleton_inj.1 (f'.symm.trans f)))
  refine ⟨η, ⟨_, A.wt⟩, all, fun P hP s => ?_⟩
  by_cases n : ((2 : ℕ) : Zb) ∈ P
  · obtain ⟨l₁, ι₁, h₁, e₁⟩ := io 3
    exact sys_loc w h₁ e₁ (all 3 l₁ ι₁ h₁ e₁) P hP s fun m => hP.ne_top ((Ideal.eq_top_iff_one P).2 (by
      simpa [show (3 : Zb) - 2 = 1 by norm_num] using sub_mem m n))
  · exact sys_loc w h₀ e₀ A.rc P hP s n
end LocalCoefficients.Lift
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing AutomorphicRepresentationsGL.La
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k] {ι : Ql l ≃+* ℂ} {ν μ : G → Ql l}
theorem chP_parQ_eq_recL (x : Pt) {c : x.Kˣ →* ℂˣ} (hc : Continuous c) (w : x.W) : chP x (parameterOfQuasicharacter x c) w = c (weilReciprocityMap x w) := by
  rw [parameterCharacter_eq_invariant weil, parameterOfQuasicharacter, invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((LocalCoefficients.wlf.rc.ch1 x _).2 ⟨c, hc, rfl⟩)), chQ, subgroupExtendByZero_of_mem₂ _ w.2]
theorem isRC_of_isGal0 (S : SupercuspidalCorrespondenceExists) {η : Hecke k} {ρ} (h : IsGal0 (fc η) l ι ρ) : IsGaloisCharacterOfHecke ι η (c1 (gen ρ)) :=
  ⟨c1_chr h.rep, fun P hP hl w => by
    have := PotentialAutomorphySpecializations.tr_of_par (ι := ι) (x := ptk k P hP) hl (isRep_genericFibre (h.rep.mono inf_le_right)) w.2
    rw [show wdPar (ptk k P hP) ι _ = _ from h.ne P hP hl, parT_cusp_eq_parQ S, chP_parQ_eq_recL _ (η.loc_cont _)] at this
    exact Eq.trans (by simp [c1, trace]) this⟩
theorem rc_uniq {χ : Hecke k} (h : IsGaloisCharacterOfHecke ι χ ν) (h' : IsGaloisCharacterOfHecke ι χ μ) : ∀ g ∈ Gal k, ν g = μ g := fun _ hg =>
  GaloisRepresentationBasics.dense_frob LocalCoefficients.wlf.cheb inferInstance h.1.2.2 h'.1.2.2 ((ae_off l Fact.out).mono fun P hP hl φ hφ =>
    have m : φ⁻¹ ∈ (ptk k P hP).W := inv_mem (Subgroup.subset_closure hφ)
    ι.injective ((h.2 P hP hl ⟨_, m⟩).trans (h'.2 P hP hl ⟨_, m⟩).symm)) hg
theorem gen_inj {a b : Rep 1 (Ol l)} {g} (h : c1 (gen a) g = c1 (gen b) g) : a g = b g :=
  c1_ext (Subtype.ext h)
theorem mem_inertia_of_norm_recL_eq_one (x : Pt) {w : x.W} (h : ‖(weilReciprocityMap x w).val‖ = 1) : (w : G) ∈ LocalInertiaGroup x.k x.P := by
  have := SymplecticTransfer.norm_of_val _ (LocalCoefficients.wlf.rc.val x w)
  rw [h, eq_comm, zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ _).le (SymplecticTransfer.one_lt_residueCard₇ _).ne'] at this
  exact (weil.ker _ _ w.2).1.1 this
theorem ex_ev {F : Fld} [NumberField F] (p : Plus F k) (ι : Ql l ≃+* ℂ) (h : IsChr (Gal F) μ) (ev : IsCyclotomicPowerModTwoUpToFinite F μ 0) :
    ∃ χ : Hecke F, IsGaloisCharacterOfHecke ι χ μ ∧ (∀ (v : RP F) c, IsConjAt F v.1 c → (χ.re v (-1) : ℂ) = ι (μ c)) ∧
      ∃ a : ℤ, ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ (2 * a) := by
  obtain ⟨a, N, fN, e⟩ := ev
  obtain ⟨χ, a1, -, a3, a4⟩ := ex_chi LocalCoefficients.wlf ClassFieldsTheory.classFieldTheory_of_reciprocity.gr p (2 * a) 0
  let d : Gal F →* ℂˣ := MonoidHom.toHomUnits ⟨⟨fun g => ι (μ g * (eps l g ^ (2 * a))⁻¹), by
    simp [h.2.1, GaloisComparison.eps_one]⟩, fun x y => by
      simp only [Subgroup.coe_mul, h.1 _ x.2 _ y.2, GaloisComparison.eps_mul, mul_zpow, ← map_mul]; congr 1; ring⟩
  have dv : ∀ g, (d g : ℂ) = ι (μ g * (eps l g ^ (2 * a))⁻¹) := fun _ => rfl
  have d1 : ∀ g : Gal F, (g : G) ∈ Gal N → d g = 1 := fun g hg => Units.ext (by
    rw [dv, e g ⟨g.2, hg⟩, zero_add, mul_inv_cancel₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _))]; simp)
  have cd := cont_fin fN d1
  obtain ⟨η, A⟩ := exists_artin_heckeCharacter ClassFieldsTheory.classFieldTheory_of_reciprocity cd
  refine ⟨η.mul χ, ⟨h, fun P hP hl w => ?_⟩, fun v c hc => ?_, a, fun x => ?_⟩
  · have m := ((weil.le (ptk F P hP)).2 w.2).2
    have h4 := (LocalCoefficients.wlf.hecke.spec F ℂˣ d cd).2.2.2 (ptk F P hP).v P hP (ptk F P hP).ov w ⟨w, m⟩ _ rfl (isConcentratedAt_localIdeleInclusion _ _)
    rw [mul_loc, Units.val_mul, ← (a1 l ι).2 P hP hl, Hecke.loc_apply, A]
    refine Eq.trans ?_ (congrArg (fun z : ℂˣ => (z : ℂ) * _) h4.symm)
    rw [dv, ← map_mul, nu, pow_zero, mul_one, inv_mul_cancel_right₀ (zpow_ne_zero _ (AutomorphicRepresentationsGL.eps_ne _))]
  · have m := conjAt_mem v.2 hc
    show ((η.re v (-1) * χ.re v (-1) : ℂˣ) : ℂ) = _
    obtain ⟨φ, -, q⟩ := id hc
    rw [Units.val_mul, a3 v c hc m, (IsArt.re ClassFieldsTheory.classFieldTheory_of_reciprocity cd A v).1 ⟨c, m⟩ hc, dv, cyclotomic_complexConjugation ⟨φ, q⟩]
    simp [_root_.zpow_mul]
  · obtain ⟨r, r0, hr⟩ := finOrd fN d1
    show ‖((η.χ x * χ.χ x : ℂˣ) : ℂ)‖ = _
    rw [Units.val_mul, norm_mul, a4, (pow_eq_one_iff_of_nonneg (norm_nonneg _) r0.ne').1 (by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, IsArt.pow cd A r hr]; simp : ‖(η.χ x : ℂ)‖ ^ r = 1), one_mul]
theorem character_complexConj_independent {F : Fld} (p : Plus F k) (cm : IsCMField k) (h : IsChr (Gal k) ν) (h' : IsHom (Gal F) μ) {c c'}
    (hc : IsCx c) (hc' : IsCx c') (e : ∀ g ∈ Gal k, ν g * ν (c * g * c) = μ g) : μ c' = μ c := by
  have m := P.idx p (P.cx p hc) (P.cx p hc') (P.complexConj_not_mem_gal_of_isCMField p cm hc) (P.complexConj_not_mem_gal_of_isCMField p cm hc')
  have := e _ m
  rw [← h.1 _ m _ (P.conj_mul_conj_mem_gal p hc m), ← mul_assoc c c, complexConjugation_sq hc, one_mul, mul_assoc c, ← mul_assoc c', complexConjugation_sq hc', one_mul,
    complexConjugation_sq hc, h.2.1] at this
  rw [← mul_one (μ c), this, ← h' _ (P.cx p hc) _ (gal_anti (P.le p) m), ← mul_assoc, complexConjugation_sq hc, one_mul]
def GRp (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (ν : G → Ql l) : Prop := ∀ (η : Hecke k) (F : Fld) [NumberField F]
  (χ : Hecke F), IsGaloisCharacterOfHecke ι η ν → η.cusp.IsRegularAlgebraic → IsPolarizedPair₂ (fc η) F χ → ∃ ρ, IsGal0 (fc η) l ι ρ
theorem core (S : SupercuspidalCorrespondenceExists) {F : Fld} (p : Plus F k) (cm : IsCMField k) (ι : Ql l ≃+* ℂ) {R : Rep 1 (Ol l)}
    (H : GRp ι k (c1 (gen R))) (r : IsRep (Gal k) R) (h : IsChr (Gal F) μ) (ev : IsCyclotomicPowerModTwoUpToFinite F μ (1 - ((1 : ℕ) : ℤ))) {c} (hc : IsCx c)
    (e : ∀ g ∈ Gal k, c1 (gen R) g * c1 (gen R) (c * g * c) = μ g) (mc : μ c = -1) (ht : HodgeTateCharacter k (c1 (gen R))) :
    ∃ (η : Hecke k) (ρ : _), IsPolarizedAutomorphicPair F (fc η) ι ρ μ ∧ IsGaloisCharacterOfHecke ι η (c1 (gen R)) ∧ ∀ g ∈ Gal k, ρ g = R g := by
  have := P.fd p
  have := nf F
  obtain ⟨η, a, A⟩ := exists_algebraicHeckeChar ι (c1_chr r) (ht.la _)
  obtain ⟨χ, a1, a2, a3⟩ := ex_ev p ι h (by simpa using ev)
  have sg : ∀ v, χ.re v (-1) = (-1) ^ 1 := fun v => by
    obtain ⟨c', q⟩ := exists_conjAt F v.1
    obtain ⟨φ, -, q'⟩ := id q
    exact Units.ext (by rw [a2 v c' q, character_complexConj_independent p cm (c1_chr r) h.1 hc ⟨φ, q'⟩ e, mc]; simp)
  have q := polA0_of_isRC p A.rc a1 hc e fun v v' => by rw [sg, sg]
  obtain ⟨ρ, g⟩ := H η F χ A.rc ⟨_, A.wt⟩ ⟨q, fun _ => ⟨sg, a3⟩⟩
  exact ⟨η, ρ, ⟨this, χ, μ, ⟨_, A.wt⟩, ⟨q, fun _ => sg⟩, a1, g, fun g _ => by simp⟩, A.rc,
    fun x hx => gen_inj (rc_uniq (isRC_of_isGal0 S g) A.rc x hx)⟩
theorem iso_of {A : Type} [CommRing A] {n} {H : Subgroup G} {a b : Rep n A} (h : ∀ g ∈ H, b g = a g) : Iso H a b :=
  ⟨1, fun g hg => by simp [h g hg]⟩
end LocalCoefficients.Lift
end
end
