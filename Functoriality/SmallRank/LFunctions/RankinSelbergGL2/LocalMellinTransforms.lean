import Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ArchimedeanWhittakerUnfolding
import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
section
open NumberField Matrix MeasureTheory Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Function (update)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb Xs)
open Polynomial
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {N j : ℕ}
instance : (ηC.prod ηR).IsHaarMeasure := Measure.prod.instIsHaarMeasure _ _
instance : SigmaFinite (ηC.prod ηR) := inferInstance
def ex (l τ : ℝ) : ℝ := Real.exp (-(l * τ))
def BesselTorusFunction (μ : ℝ) (t : ℂˣ) : ℂ := (LC t : ℂ) ^ (((1 - μ) / 2 : ℝ) : ℂ) * GammaWeightedTransform μ (ex 1) (LC t)
theorem ofReal_mul_cpow_of_pos₂ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) : ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha.le hb.le]
open C4 in
theorem sum_abs {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z : ∀ v, X v → ℂ → ℂ} {P : Pl K → ℂ[X]} {E Ψ : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} (hE : IsInverseEulerProduct P E)
    (a : ∀ v, ∃ (ι : Type) (_ : Fintype ι) (x : ι → X v), (∀ i, ok v (x i)) ∧
      ∀ᶠ s in lR, (∑ i, Z v (x i) s) * (P v).eval (Xs v s) = 1)
    (b : ∀ v ∉ S, ok v (x0 v)) (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) → ∃ I, Differentiable ℂ I ∧
      ∀ᶠ s in lR, ∀ a, HasProd (fun v => Z v (W v) s) a → I s = Ψ s * a) :
    ∃ I, Differentiable ℂ I ∧ ∀ᶠ s in lR, I s = Ψ s * (E s)⁻¹ := by
  choose ι _ x a1 a2 using a
  obtain ⟨x₁, e1, e2⟩ := hE
  let W : (∀ v : S, ι v) → ∀ v, X v := fun i v => if h : v ∈ S then x v (i ⟨v, h⟩) else x0 v
  choose I d1 d3 using fun i => d (W i) (fun v => by
    simp only [W]; split_ifs with h
    exacts [a1 _ _, b v h]) fun v h => dif_neg h
  refine ⟨fun s => ∑ i, I i s, by fun_prop, ?_⟩
  filter_upwards [eventually_all.2 d3, ev_lR.2 ⟨_, e2⟩, c, (eventually_all_finset S).2 fun v _ => a2 v] with s h1 h2 h3 h4
  have : ∀ i, I i s = Ψ s * ((E s)⁻¹ * ∏ v : S, Z v (x v (i v)) s * (P v).eval (Xs v.1 s)) := fun i => by
    rw [h1 i _ (hp_mod (S := S) (e := fun v => Z v (W i v) s * (P v).eval (Xs v s)) h2.2.2
      (fun v _ => by have := h2.2.1 v; field_simp) fun v hv => by
        simp only [W, dif_neg hv]; exact eq_inv_of_mul_eq_one_left (h3 v hv)), ← Finset.prod_coe_sort]
    simp [W]
  simp only [this, ← Finset.mul_sum]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ)
    fun (v : S) i => Z v (x v i) s * (P v).eval (Xs v.1 s), Finset.prod_eq_one fun v _ => by
      rw [← Finset.sum_mul]; exact h4 v v.2, mul_one]
variable {ρ : Cusp K (Fin (1 + 1 + j))} {w : CP K → LF (1 + 1 + j)} {W0 : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ}
theorem others (S : KirillovOneComplexPlace) (B : Base ρ w W0) (z : ℂ) {v F} (h : IsAdmissibleOperatorImage ρ w v F) : ∃ (W : CP K → LF _) (f : CP K → LF 1) (Ω : Set _),
    W v = F ∧ (∀ u, IsAdmissibleOperatorImage ρ w u (W u)) ∧ Nar z Ω ∧ ∀ u, u ≠ v → Bump Ω (f u) ∧ om (by omega) (W u) = fun t => f u (sc t) := by
  obtain ⟨Ω, a, b⟩ := exists_mem_nhds_one_nar z
  choose W f p q r using fun u => B.exists_kirillov_bump_of_oneComplexPlace S u a
  refine ⟨update W v F, f, Ω, by simp, fun u => ?_, b, fun u hu => ⟨q u, funext fun t => by simp [hu, om, r]⟩⟩
  by_cases e : u = v
  · subst e; simpa using h
  · simpa [e] using p u
theorem eventually_mellinIntegrable_om (hI : GlobalIntegralEntire) (hE : Euler) (hU : CuspidalUnfolding) (S : KirillovOneComplexPlace) (B : Base ρ w W0) {χ : Cusp K (Fin 1)} (D : C4.Dat ρ χ)
    (f1 : SmoothWhittakerFactorisation false χ 1) {v F} (h : IsAdmissibleOperatorImage ρ w v F) : ∀ᶠ s in lR, MellinIntegrable ηC LC (om (by omega) F) s := by
  have l : 1 < 1 + 1 + j := by omega
  obtain ⟨W, f, Ω, rfl, a, -, b⟩ := others S B 0 h
  obtain ⟨ν, hν, c, -, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  obtain ⟨c', -, g⟩ := global_integral_eq_arch_mul_euler hI hE one_pos l D.g hν
  obtain ⟨Q, Qd, ε, J⟩ := C4.exJ D (by omega) one_pos
  have : ∀ p, ∃ x : C4.LocalWhittakerPair _ 1 p, C4.okJ ρ χ p x ∧ ∀ s, PsiJ (psi p) 0 x.1 x.2 s = 1 := fun p => by
    obtain ⟨W', a, b⟩ := (D.g' p).inv.one
    obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt (j := 0) (D.g p) (D.g' p).inv l (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont p) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne p) a b
    exact ⟨(W, W'), ⟨c, a⟩, fun s => (d.zt _ s).2⟩
  choose x x1 x2 using this
  let Y : ∀ p : Pl K, C4.LocalWhittakerPair (1 + 1 + j) 1 p := fun p => if p ∈ D.S then x p else (D.W p, D.W' p)
  have o : ∀ p, C4.okJ ρ χ p (Y p) := fun p => by
    simp only [Y]; split_ifs with h; exacts [x1 p, ⟨(D.w p h).1, (D.w' p h).1⟩]
  obtain ⟨φ', A⟩ := aut_of (m := 1 + 1 + j) hU one_pos (fun p => (D.g' p).inv) f1
    (D.adm' (W := fun p => (Y p).2) (fun p => (o p).2) fun p hp => by simp [Y, hp])
  obtain ⟨I, -, k⟩ := g _ 1 (B.all a) continuous_const (fun u hu g => by
    rw [show u = 1 from Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))]; simp [cb, genericUnipotentCharacter, superdiagSum_one₂]) _ _ _
    (D.adm (W := fun p => (Y p).1) (fun p => (o p).1) fun p hp => by simp [Y, hp]) A
  filter_upwards [(lR_add ((((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2)).eventually (k.and (D.valJ (by omega) one_pos J l))] with s z
  have := (int1 P (fun u => continuous_om₂ l.le (B.cont (a u))) _ (af1 l.le W _)).2 (z.1.2 fun p => by
    by_cases hp : p ∈ D.S
    · simp [Y, hp, x2]
    · simp only [Y, if_neg hp]; exact left_ne_zero_of_mul_eq_one (z.2 p hp).1) v fun u hu e => by
      simpa [(b u hu).2, sc, (b u hu).1.2.1] using congrFun e 1
  rwa [add_sub_cancel_right] at this
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open Polynomial C4
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem gam_rel {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} {Ψ Ψd a₁ b₁ : ℂ → ℂ} {σ P Pd} {ε : Pl K → ℂ → ℂ}
    (h : Pack Ψ Ψd σ P Pd fun s => ∏ᶠ v, ε v s) (d : Differentiable ℂ Ψd) (d0 : Ψd ≠ 0) (s0 : σ ≠ 0) (G : GammaFactorFunctionalEquation π π' a₁ b₁)
    (J : IsLocalFactorData π π' P Pd ε) : ∃ a : ℂ → ℂ, Differentiable ℂ a ∧ a ≠ 0 ∧
      ∀ᶠ s in lR, a s * a₁ s * Ψ s = σ * Ψd (1 - s) * (a s * b₁ s) := by
  obtain ⟨a, b, da, db, a0, -, r⟩ := pack_ab h d d0 s0
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, e⟩ := pack_gam h d d0 da db r
  obtain ⟨da₁, db₁, -, -, G⟩ := G
  obtain ⟨f₁, g₁, Q₁, df₁, dg₁, dQ₁, Q1, lf₁, lg₁, e₁⟩ := G P Pd ε J
  obtain ⟨-, -, -, -, -, -, E, Ed, -, -, c1, c2, -⟩ := h
  have u1 := ext_lR (df.mul dQ₁) (df₁.mul dQ) (((eventually_eq_of_isFinitePart c1 lf).and (eventually_eq_of_isFinitePart c1 lf₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have u2 := ext_lR (dg.mul (refl_d dQ₁)) (dg₁.mul (refl_d dQ)) (((eventually_eq_of_isFinitePart c2 lg).and (eventually_eq_of_isFinitePart c2 lg₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have f0 : f₁ ≠ 0 := ne_of_fr (((fr_ne dQ₁ Q1).and_eventually ((eventually_eq_of_isFinitePart c1 lf₁).and c1.ne)).mono fun s z => by
    rw [z.2.1]; exact mul_ne_zero z.1 (inv_ne_zero z.2.2))
  have k : (fun s => a₁ s * b s - a s * b₁ s) = 0 := by_contra fun z =>
    mul_ne (by fun_prop) (df₁.mul dQ) z (mul_ne df₁ dQ f0 Q0) (funext fun s => by
      have p := congrFun u1 s
      have q := congrFun u2 (1 - s)
      simp only [Pi.mul_apply, sub_sub_cancel, Pi.zero_apply] at p q ⊢
      linear_combination (-a₁ s * b s) * p + a₁ s * Q₁ s * e s + a₁ s * a s * (∏ᶠ v, ε v s) * q - a s * Q s * e₁ s)
  exact ⟨a, da, a0, r.mono fun s z => by
    have := congrFun k s
    simp only [Pi.zero_apply] at this
    linear_combination (-a₁ s) * z + σ * Ψd (1 - s) * this⟩
theorem theta_cpt [IsTotallyComplex K] {j} {Θ : CP K → (Fin j → Fin 1 → ℂ) → ℝ} (h : ∀ v, HasCompactSupport (Θ v)) :
    HasCompactSupport fun x : Fin j → Fin 1 → ArchimedeanCompletionProduct K => ∏ v, Θ v fun a b => (x a b).2 v := by
  obtain ⟨R, hR⟩ := (isCompact_iUnion fun v => (h v).isCompact).isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall 0 |R|) fun x hx => by_contra fun z => hx ?_
  refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun a =>
    (pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun b => max_le (by
      rw [Subsingleton.elim (x a b).1 0, norm_zero]; exact abs_nonneg R) ((pi_norm_le_iff_of_nonneg (abs_nonneg R)).2 fun v => ?_))
  have := mem_closedBall_zero_iff.1 (hR (mem_iUnion.2 ⟨v, subset_tsupport _
    (Finset.prod_ne_zero_iff.1 z v (Finset.mem_univ v))⟩))
  exact (((norm_le_pi_norm (fun b => (x a b).2 v) b).trans (norm_le_pi_norm (fun a b => (x a b).2 v) a)).trans this).trans (le_abs_self R)
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.PoleEstimates
open scoped Classical ComplexConjugate ComplexOrder ENNReal NNReal Matrix.Norms.Operator
open AutomorphicRepresentationsGL LocalIntegrandEulerProduct ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR emb Xs)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {j : ℕ}
variable {ρ : Cusp K (Fin (1 + 1 + j))} {w : CP K → LF (1 + 1 + j)} {W0 : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ}
def ee (j : ℕ) : ℂ := (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2
theorem setup (hE : Euler) (hU : CuspidalUnfolding) (S : KirillovOneComplexPlace) (B : Base ρ w W0) {χ : Cusp K (Fin 1)} (D : C4.Dat ρ χ)
    (f1 : SmoothWhittakerFactorisation false χ 1) (l : 1 < 1 + 1 + j) (v : CP K) (y : ℂ) {F} (h : IsAdmissibleOperatorImage ρ w v F) :
    ∃ (μ : Measure (G K 1)) (Df : Set (G K 1)) (φ' : G K 1 → ℂ) (Wf : ∀ p : Pl K, GLv (Fin (1 + 1 + j)) p → ℂ)
      (W : CP K → LF (1 + 1 + j)) (Ξ : ℂ → ℂ),
      μ.IsHaarMeasure ∧ IsRationalFundamentalDomain 1 μ Df ∧ Au φ' ∧ (∃ r B, HasModerateGrowth₃ r B φ') ∧ Adm true ρ Wf ∧ (∀ u, IsAdmissibleOperatorImage ρ w u (W u)) ∧ W v = F ∧
      (∀ G' : ℂ → ℂ, Differentiable ℂ G' → G' ≠ 0 → ∃ᶠ s in lR, G' s * Ξ s ≠ 0) ∧
      ∀ F' φ, Continuous F' → IsSmoothBoundedCuspidal φ → PartialWhittakerCoefficient (χb K true) 1 φ = pW (pr (update W v F')) Wf →
        ∀ᶠ s in lR, GlobalRankinSelbergIntegral₂ l.le (χb K true) μ Df φ φ' (s + ee j) = MellinIntegral ηC LC (om l.le F') s * Ξ s := by
  obtain ⟨W, f, Ω, rfl, a, b, r⟩ := others S B y h
  obtain ⟨ν, hν, c, c0, P⟩ := ms1 (K := K) (Measure.pi fun _ => ηC)
  obtain ⟨c', μ, Df, c'0, hμ, hD, g⟩ := global_integral_eq_arch_mul_hasProd hE one_pos l D.g hν
  obtain ⟨Q, Qd, ε, J⟩ := C4.exJ D (by omega) one_pos
  have : ∀ p, ∃ x : C4.LocalWhittakerPair _ 1 p, C4.okJ ρ χ p x ∧ ∀ s, PsiJ (psi p) 0 x.1 x.2 s = 1 := fun p => by
    obtain ⟨W', a, b⟩ := (D.g' p).inv.one
    obtain ⟨W, c, d⟩ := exists_whittaker_integral_one_of_lt (j := 0) (D.g p) (D.g' p).inv l (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont p) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne p) a b
    exact ⟨(W, W'), ⟨c, a⟩, fun s => (d.zt _ s).2⟩
  choose x x1 x2 using this
  let Y : ∀ p : Pl K, C4.LocalWhittakerPair (1 + 1 + j) 1 p := fun p => if p ∈ D.S then x p else (D.W p, D.W' p)
  have o : ∀ p, C4.okJ ρ χ p (Y p) := fun p => by
    simp only [Y]; split_ifs with h; exacts [x1 p, ⟨(D.w p h).1, (D.w' p h).1⟩]
  obtain ⟨φ', A⟩ := aut_of (m := 1 + 1 + j) hU one_pos (fun p => (D.g' p).inv) f1
    (D.adm' (W := fun p => (Y p).2) (fun p => (o p).2) fun p hp => by simp [Y, hp])
  have adm : Adm true ρ fun p => (Y p).1 := D.adm (W := fun p => (Y p).1) (fun p => (o p).1) fun p hp => by simp [Y, hp]
  obtain ⟨E, x₁, -, e2⟩ := (D.ep (by omega) one_pos J).1
  let a₀ : ℂ → ℂ := fun s => (E s)⁻¹ * ∏ p ∈ D.S, (Q p).eval (Xs p s)
  have hprod : ∀ᶠ s in lR, a₀ s ≠ 0 ∧ HasProd (fun p => PsiJ (psi p) 0 (Y p).1 (Y p).2 s) (a₀ s) := by
    filter_upwards [ev_lR.2 ⟨x₁, e2⟩, D.valJ (by omega) one_pos J l] with s h2 h3
    refine ⟨mul_ne_zero (inv_ne_zero h2.1) (Finset.prod_ne_zero_iff.2 fun p _ => h2.2.1 p),
      C4.hp_mod h2.2.2 (fun p hp => ?_) fun p hp => ?_⟩
    · have := h2.2.1 p
      simp only [Y, if_pos hp, x2]
      field_simp
    · simp only [Y, if_neg hp]
      exact eq_inv_of_mul_eq_one_left (h3 p hp).1
  let T : ℂ → ℂ := fun s => ∏ u ∈ Finset.univ.erase v, MellinIntegral ηC LC (om l.le (W u)) s
  have bm := fun u hu => differentiable_mellin_mul_and_ne_zero b (r u hu).1 (g := fun _ => 1) measurable_const (C := 1) fun _ => ⟨one_pos, le_rfl⟩
  simp only [Complex.ofReal_one, mul_one] at bm
  have dT : Differentiable ℂ T := Differentiable.fun_finsetProd fun u hu => by
    rw [(r u (Finset.ne_of_mem_erase hu)).2]; exact (bm u (Finset.ne_of_mem_erase hu)).1
  have T0 : T ≠ 0 := fun e => by
    have := congrFun e y
    obtain ⟨u, hu, z⟩ := Finset.prod_eq_zero_iff.1 this
    rw [(r u (Finset.ne_of_mem_erase hu)).2] at z
    exact (bm u (Finset.ne_of_mem_erase hu)).2 z
  refine ⟨μ, Df, φ', fun p => (Y p).1, W, fun s => c' * (c * T s) * a₀ (s + ee j), hμ, hD, A.au, A.mg, adm, a, rfl,
    fun G' dG G0 => ?_, fun F' φ cF hφ e => ?_⟩
  · refine (((C4.fr_ne (dG.mul dT) (C4.mul_ne dG dT G0 T0)).and_eventually
      ((lR_add (ee j)).eventually hprod)).mono fun s z => ?_)
    have h1 : G' s * T s ≠ 0 := z.1
    have h2 := z.2.1
    have h3 : (c' : ℂ) ≠ 0 := by exact_mod_cast c'0.ne'
    have h4 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
    have : G' s * (c' * (c * T s) * a₀ (s + ee j)) = c' * c * (G' s * T s) * a₀ (s + ee j) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h3 h4) h1) h2
  · have cu : ∀ u, Continuous (update W v F' u) := fun u => by
      by_cases e : u = v
      · subst e; simpa using cF
      · simpa [e] using B.cont (a u)
    have k := g (pr (update W v F')) 1 φ hφ continuous_const (fun u hu g => by
      rw [show u = 1 from Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one (hu.2 v))]; simp [cb, genericUnipotentCharacter, superdiagSum_one₂])
      _ _ _ adm A e
    filter_upwards [(lR_add (ee j)).eventually (k.and hprod)] with s z
    rw [z.1 _ z.2.2, (int1 P (fun u => continuous_om₂ l.le (cu u)) _ (af1 l.le (update W v F') _)).1,
      show s + ee j - (((1 + 1 + j : ℕ) : ℂ) - (1 : ℕ)) / 2 = s from add_sub_cancel_right _ _,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v)]
    have e3 : ∏ u ∈ Finset.univ.erase v, MellinIntegral ηC LC (om l.le (update W v F' u)) s = T s :=
      Finset.prod_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
    rw [e3, Function.update_self]
    ring
end RankinSelbergTheory.PoleAnalysis.PoleEstimates
end
end
