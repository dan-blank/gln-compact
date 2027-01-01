import Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanStatements
import Functoriality.SmallRank.TraceFormula.GeometricComparison.Main
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
def pL : (CMLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n) →*
    ((Fin (m + 1) → CMLocalGLProduct n T) × ∀ u : N, GLv (Fin n) (b.w u)) × (FiniteAdelicGLAwayFrom₂ n b.SL × ArchimedeanGL₄ L n) :=
  ((MonoidHom.pi fun _ => (MonoidHom.fst _ _).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.pi fun u => ((b.le u).j n).comp ((Pi.evalMonoidHom _ u).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))))).prod
    ((b.jS.comp ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))).prod
      ((jR n wI).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison
open Subgroup (mem_centralizer_singleton_iff)
section tor
variable {G A C D ι : Type} {B : ι → Type} [Group G] [Group A] [Group C] [Group D] [∀ u, Group (B u)] [TopologicalSpace G]
  [TopologicalSpace A] [TopologicalSpace C] [TopologicalSpace D] [∀ u, TopologicalSpace (B u)] [IsTopologicalGroup G]
  [IsTopologicalGroup A] [IsTopologicalGroup C] [IsTopologicalGroup D] [∀ u, IsTopologicalGroup (B u)]
  (e : G ≃ₜ* (A × ∀ u, B u) × (C × D)) (g : G)
def centralizerProductEquiv : ElementCentralizer g ≃ₜ* (ElementCentralizer (e g).1.1 × ∀ u, ElementCentralizer ((e g).1.2 u)) × (ElementCentralizer (e g).2.1 × ElementCentralizer (e g).2.2) where
  toFun t := by
    have h : e t * e g = e g * e t := by rw [← map_mul, ← map_mul, mem_centralizer_singleton_iff.1 t.2]
    exact ((⟨(e t).1.1, mem_centralizer_singleton_iff.2 (congrArg (·.1.1) h)⟩,
      fun u => ⟨(e t).1.2 u, mem_centralizer_singleton_iff.2 (congrFun (congrArg (·.1.2) h) u)⟩),
      (⟨(e t).2.1, mem_centralizer_singleton_iff.2 (congrArg (·.2.1) h)⟩,
       ⟨(e t).2.2, mem_centralizer_singleton_iff.2 (congrArg (·.2.2) h)⟩))
  invFun t := ⟨e.symm ((t.1.1.1, fun u => (t.1.2 u).1), (t.2.1.1, t.2.2.1)), mem_centralizer_singleton_iff.2 (e.injective (by
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Prod.ext (Prod.ext (mem_centralizer_singleton_iff.1 t.1.1.2)
      (funext fun u => mem_centralizer_singleton_iff.1 (t.1.2 u).2))
      (Prod.ext (mem_centralizer_singleton_iff.1 t.2.1.2) (mem_centralizer_singleton_iff.1 t.2.2.2))))⟩
  left_inv t := Subtype.ext (by simp)
  right_inv t := by simp
  map_mul' s t := by ext <;> simp
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk ?_ (continuous_pi fun u => ?_)) (Continuous.prodMk ?_ ?_) <;>
      refine Continuous.subtype_mk ?_ _ <;> fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (e.symm.continuous.comp ?_) _; fun_prop
end tor
section prp
variable {T H T' H' : Type} [Group T] [Group H] [Group T'] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
theorem proper_prodMap {i : T →* H} {i' : T' →* H'} {θ : H →* H} {θ' : H' →* H'} {δ : H} {δ' : H'}
    (h : IsTwistedConjProperMod i θ δ) (h' : IsTwistedConjProperMod i' θ' δ') : IsTwistedConjProperMod (i.prodMap i') (θ.prodMap θ') (δ, δ') := by
  intro Q hQ
  obtain ⟨C₁, hC₁, hx₁⟩ := h _ (hQ.image continuous_fst)
  obtain ⟨C₂, hC₂, hx₂⟩ := h' _ (hQ.image continuous_snd)
  refine ⟨C₁ ×ˢ C₂, hC₁.prod hC₂, fun x hxQ => ?_⟩
  obtain ⟨t₁, q₁, hq₁, e₁⟩ := hx₁ x.1 ⟨_, hxQ, rfl⟩
  obtain ⟨t₂, q₂, hq₂, e₂⟩ := hx₂ x.2 ⟨_, hxQ, rfl⟩
  exact ⟨(t₁, t₂), (q₁, q₂), ⟨hq₁, hq₂⟩, Prod.ext e₁ e₂⟩
end prp
theorem continuous_hasCompactSupport_prod_mul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {φ : X → ℂ} {ψ : Y → ℂ}
    (h : Continuous φ ∧ HasCompactSupport φ) (h' : Continuous ψ ∧ HasCompactSupport ψ) :
    Continuous (fun y : X × Y => φ y.1 * ψ y.2) ∧ HasCompactSupport (fun y : X × Y => φ y.1 * ψ y.2) := by
  refine ⟨(h.1.comp continuous_fst).mul (h'.1.comp continuous_snd), HasCompactSupport.intro (h.2.prod h'.2) fun y hy => ?_⟩
  simp only [Set.mem_prod, not_and_or] at hy
  rcases hy with hy | hy
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
  · rw [image_eq_zero_of_notMem_tsupport hy]; simp
section fac
variable {H A C D ι T TA TC TD : Type} {B TB : ι → Type} [Fintype ι]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
  [Group C] [TopologicalSpace C] [MeasurableSpace C] [LG C] [Group D] [TopologicalSpace D] [MeasurableSpace D] [LG D]
  [∀ u, Group (B u)] [∀ u, TopologicalSpace (B u)] [∀ u, MeasurableSpace (B u)] [∀ u, LG (B u)]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] [Group TA] [TopologicalSpace TA] [MeasurableSpace TA] [LG TA]
  [Group TC] [TopologicalSpace TC] [MeasurableSpace TC] [LG TC] [Group TD] [TopologicalSpace TD] [MeasurableSpace TD] [LG TD]
  [∀ u, Group (TB u)] [∀ u, TopologicalSpace (TB u)] [∀ u, MeasurableSpace (TB u)] [∀ u, LG (TB u)]
theorem oi2 (hQT : QuotientIntegralTransport) (hQM : QuotientIntegralExistence) (νC : Measure TC) [IsTwoSidedHaarMeasure νC] (μC : Measure C) [IsTwoSidedHaarMeasure μC] (νD : Measure TD) [IsTwoSidedHaarMeasure νD]
    (μD : Measure D) [IsTwoSidedHaarMeasure μD] (iC : TC →* C) (hiC : Topology.IsClosedEmbedding iC) (iD : TD →* D)
    (hiD : Topology.IsClosedEmbedding iD) (θC : C →* C) (θD : D →* D) (cC : Continuous θC) (cD : Continuous θD)
    (δC : C) (δD : D) (fC : ∀ t, (θC (iC t))⁻¹ * δC * iC t = δC) (fD : ∀ t, (θD (iD t))⁻¹ * δD * iD t = δD)
    (pC : IsTwistedConjProperMod iC θC δC) (pD : IsTwistedConjProperMod iD θD δD) (φC : C → ℂ) (φD : D → ℂ) (gC : Continuous φC ∧ HasCompactSupport φC)
    (gD : Continuous φD ∧ HasCompactSupport φD) :
    TwistedOrbitalIntegral₂ (iC.prodMap iD) (νC.prod νD) (μC.prod μD) (θC.prodMap θD) (δC, δD) (fun y => φC y.1 * φD y.2) =
      TwistedOrbitalIntegral₂ iC νC μC θC δC φC * TwistedOrbitalIntegral₂ iD νD μD θD δD φD := by
  have jC := int_tw hQM νC μC iC hiC θC cC _ φC gC.1 gC.2 fC pC
  have jD := int_tw hQM νD μD iD hiD θD cD _ φD gD.1 gD.2 fD pD
  have mC : Measurable (fun y => φC ((θC y)⁻¹ * δC * y)) := (gC.1.comp (by fun_prop)).measurable
  have mD : Measurable (fun y => φD ((θD y)⁻¹ * δD * y)) := (gD.1.comp (by fun_prop)).measurable
  exact ((hQT TC C νC μC iC hiC TD D νD μD iD hiD).2.2 _ _ mC (inv_tw iC θC _ φC fC) mD (inv_tw iD θD _ φD fD) jC jD).2
theorem twistedOrbitalIntegral_four_factors (hQT : QuotientIntegralTransport) (hQP : QuotientIntegralProduct) (hQM : QuotientIntegralExistence) (μ : Measure H) [IsTwoSidedHaarMeasure μ] (μA : Measure A) [IsTwoSidedHaarMeasure μA]
    (μB : ∀ u, Measure (B u)) [∀ u, IsTwoSidedHaarMeasure (μB u)] (μC : Measure C) [IsTwoSidedHaarMeasure μC] (μD : Measure D) [IsTwoSidedHaarMeasure μD]
    (e : H ≃ₜ* (A × ∀ u, B u) × (C × D)) (he : μ.map e = (μA.prod (Measure.pi μB)).prod (μC.prod μD))
    (i : T →* H) (hi : Topology.IsClosedEmbedding i) (iA : TA →* A) (hiA : Topology.IsClosedEmbedding iA)
    (iB : ∀ u, TB u →* B u) (hiB : ∀ u, Topology.IsClosedEmbedding (iB u)) (iC : TC →* C)
    (hiC : Topology.IsClosedEmbedding iC) (iD : TD →* D) (hiD : Topology.IsClosedEmbedding iD)
    (s : T ≃ₜ* (TA × ∀ u, TB u) × (TC × TD)) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB (iC.prodMap iD) (s t))
    (νA : Measure TA) [IsTwoSidedHaarMeasure νA] (νB : ∀ u, Measure (TB u)) [∀ u, IsTwoSidedHaarMeasure (νB u)] (νC : Measure TC) [IsTwoSidedHaarMeasure νC]
    (νD : Measure TD) [IsTwoSidedHaarMeasure νD] [IsTwoSidedHaarMeasure (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm)]
    (θ : H →* H) (θA : A →* A) (θB : ∀ u, B u →* B u) (θC : C →* C) (θD : D →* D) (cA : Continuous θA)
    (cB : ∀ u, Continuous (θB u)) (cC : Continuous θC) (cD : Continuous θD)
    (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), (θC (e x).2.1, θD (e x).2.2))) (δ : H)
    (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2.1 * iC t = (e δ).2.1)
    (fD : ∀ t, (θD (iD t))⁻¹ * (e δ).2.2 * iD t = (e δ).2.2)
    (pA : IsTwistedConjProperMod iA θA (e δ).1.1) (pB : ∀ u, IsTwistedConjProperMod (iB u) (θB u) ((e δ).1.2 u)) (pC : IsTwistedConjProperMod iC θC (e δ).2.1)
    (pD : IsTwistedConjProperMod iD θD (e δ).2.2) (φA : A → ℂ) (φB : ∀ u, B u → ℂ) (φC : C → ℂ) (φD : D → ℂ)
    (gA : Continuous φA ∧ HasCompactSupport φA) (gB : ∀ u, Continuous (φB u) ∧ HasCompactSupport (φB u))
    (gC : Continuous φC ∧ HasCompactSupport φC) (gD : Continuous φD ∧ HasCompactSupport φD) :
    Integrable (fun x => (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * (φC (e y).2.1 * φD (e y).2.2)) ((θ x)⁻¹ * δ * x))
      (qm i (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm) μ) ∧
    TwistedOrbitalIntegral₂ i (((νA.prod (Measure.pi νB)).prod (νC.prod νD)).map s.symm) μ θ δ
      (fun y => φA (e y).1.1 * (∏ u, φB u ((e y).1.2 u)) * (φC (e y).2.1 * φD (e y).2.2)) =
      TwistedOrbitalIntegral₂ iA νA μA θA (e δ).1.1 φA * (∏ u, TwistedOrbitalIntegral₂ (iB u) (νB u) (μB u) (θB u) ((e δ).1.2 u) (φB u)) *
        (TwistedOrbitalIntegral₂ iC νC μC θC (e δ).2.1 φC * TwistedOrbitalIntegral₂ iD νD μD θD (e δ).2.2 φD) := by
  obtain ⟨h1, h2⟩ := side hQT hQP hQM μ μA μB (μC.prod μD) e he i hi iA hiA iB hiB (iC.prodMap iD) (hiC.prodMap hiD)
    s hs νA νB (νC.prod νD) θ θA θB (θC.prodMap θD) cA cB (cC.prodMap cD) hθ δ fA fB
    (fun t => Prod.ext (fC t.1) (fD t.2)) pA pB (proper_prodMap pC pD) φA φB (fun y => φC y.1 * φD y.2) gA gB (continuous_hasCompactSupport_prod_mul gC gD)
  exact ⟨h1, h2.trans (by
    rw [show TwistedOrbitalIntegral₂ (iC.prodMap iD) (νC.prod νD) (μC.prod μD) (θC.prodMap θD) (e δ).2 (fun y => φC y.1 * φD y.2) = _ from
      oi2 hQT hQM νC μC νD μD iC hiC iD hiD θC θD cC cD _ _ fC fD pC pD φC φD gC gD])⟩
end fac
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
theorem sep_scal {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (u : Kˣ) (h : g.val.charpoly.Separable) :
    (g * GeneralLinearGroup.scalar (Fin n) u).val.charpoly.Separable := by
  have e0 : (g * GeneralLinearGroup.scalar (Fin n) u).val = (u : K) • g.val := by
    ext i j
    simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
  rw [e0]
  set M := g.val
  let f : K[X] →+* K[X] := Polynomial.compRingHom (C ((u⁻¹ : Kˣ) : K) * X)
  have hf : ∀ p : K[X], f p = p.comp (C ((u⁻¹ : Kˣ) : K) * X) := fun _ => rfl
  have hc : C ((u⁻¹ : Kˣ) : K) * C (u : K) = 1 := by rw [← C_mul]; simp
  have hm : (charmatrix M).map f = (C ((u⁻¹ : Kˣ) : K)) • charmatrix ((u : K) • M) := by
    ext1 i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, charmatrix_apply_eq, hf, sub_comp, X_comp, C_comp]
      rw [mul_sub, C_mul (a := (u : K)), ← mul_assoc, hc, one_mul]
    · simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, charmatrix_apply_ne _ _ _ hij, hf, neg_comp, C_comp]
      rw [mul_neg, C_mul (a := (u : K)), ← mul_assoc, hc, one_mul]
  have e1 : f M.charpoly = (C ((u⁻¹ : Kˣ) : K)) ^ n * ((u : K) • M).charpoly := by
    have := RingHom.map_det f (charmatrix M)
    rw [Matrix.charpoly, this]
    change ((charmatrix M).map f).det = _
    rw [hm, Matrix.det_smul, Fintype.card_fin]; rfl
  have hu : IsUnit (C ((u⁻¹ : Kˣ) : K)) := (u⁻¹.isUnit).map C
  have c1 : IsCoprime (f M.charpoly) (f (derivative M.charpoly)) := (show IsCoprime _ _ from h).map f
  have hd : derivative (f M.charpoly) = C ((u⁻¹ : Kˣ) : K) * f (derivative M.charpoly) := by
    rw [hf, hf, derivative_comp]; simp
  have c2 : IsCoprime (f M.charpoly) (derivative (f M.charpoly)) := by
    rw [hd]; exact (isCoprime_mul_unit_left_right hu _ _).2 c1
  rw [e1, ← C_pow, derivative_C_mul] at c2
  exact (isCoprime_mul_unit_left (by rw [C_pow]; exact hu.pow n) _ _).1 c2
theorem central_zpow_archimedean_commute {K : Type} [Field K] [NumberField K] {n : ℕ} (t : ℝ) (k : ℤ) (w : ArchimedeanGL₄ K n) :
    Commute ((scA (aI t) : GA K (Fin n)) ^ k).1 w := by
  have := (a_cen t k ((w, 1) : GA K (Fin n))).eq
  exact congrArg Prod.fst this
theorem a_inf {K : Type} [Field K] [NumberField K] {n : ℕ} (t : ℝ) (k : ℤ) (w : RP K) :
    ((scA (aI t) : GA K (Fin n)) ^ k).1.1 w =
      GeneralLinearGroup.scalar (Fin n) ((Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) ^ k) := by
  let ψ : GA K (Fin n) →* GL (Fin n) ℝ := (Pi.evalMonoidHom _ w).comp ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))
  exact (map_zpow ψ _ k).trans (map_zpow (GeneralLinearGroup.scalar (Fin n)) _ k).symm
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.GeometricComparison
theorem centralizer_mul_central₂ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [IsTopologicalGroup G] (γ z : G) (hz : ∀ g, Commute z g) : ElementCentralizer (γ * z) = ElementCentralizer γ :=
  Subgroup.ext fun x => by
    rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h => (comm_of_cen x γ z hz h).eq, fun h => (Commute.mul_right h (hz x).symm).eq⟩
theorem subgroup_pred_of_eq {G : Type} [Group G] {S S' : Subgroup G} (h : S = S') (P : Subgroup G → Prop) (p : P S) : P S' := h ▸ p
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem twisted_fixed_of_four_components {H A C D ι T TA TC TD : Type} {B TB : ι → Type} [Group H] [Group A] [Group C] [Group D] [∀ u, Group (B u)] [Group T]
    [Group TA] [Group TC] [Group TD] [∀ u, Group (TB u)] [TopologicalSpace H] [TopologicalSpace A] [TopologicalSpace C]
    [TopologicalSpace D] [∀ u, TopologicalSpace (B u)]
    (e : H ≃ₜ* (A × ∀ u, B u) × (C × D)) (i : T →* H) (iA : TA →* A) (iB : ∀ u, TB u →* B u) (iC : TC →* C) (iD : TD →* D)
    (s : T ≃* (TA × ∀ u, TB u) × (TC × TD)) (hs : ∀ t, e (i t) = prodPiProdMonoidHom iA iB (iC.prodMap iD) (s t)) (θ : H →* H) (θA : A →* A)
    (θB : ∀ u, B u →* B u) (θC : C →* C) (θD : D →* D)
    (hθ : ∀ x, e (θ x) = ((θA (e x).1.1, fun u => θB u ((e x).1.2 u)), (θC (e x).2.1, θD (e x).2.2)))
    (δ : H) (fA : ∀ t, (θA (iA t))⁻¹ * (e δ).1.1 * iA t = (e δ).1.1)
    (fB : ∀ u t, (θB u (iB u t))⁻¹ * (e δ).1.2 u * iB u t = (e δ).1.2 u)
    (fC : ∀ t, (θC (iC t))⁻¹ * (e δ).2.1 * iC t = (e δ).2.1)
    (fD : ∀ t, (θD (iD t))⁻¹ * (e δ).2.2 * iD t = (e δ).2.2) (t : T) : (θ (i t))⁻¹ * δ * i t = δ :=
  fix_e e i iA iB (iC.prodMap iD) s hs θ θA θB (θC.prodMap θD) hθ δ fA fB (fun t => Prod.ext (fC t.1) (fD t.2)) t
def Phi (φ₀ : Fin (m + 1) → CMLocalGLProduct n T → ℂ) (φ : ∀ u : N, GLv (Fin n) (b.w u) → ℂ) (A : ArchimedeanGL₄ L n → ℂ) (y : GA L (Fin n)) : ℂ :=
  (∏ k, φ₀ k ((b.eL y).1.1 k)) * (∏ u, φ u ((b.eL y).1.2 u)) * (one b.SL (b.eL y).2.1 * A (b.eL y).2.2)
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
section hasse
variable {F L K : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] [Field K] [NumberField K] [Algebra F K]
theorem hasse' (hp : (Module.finrank F L).Prime) (h2 : Module.finrank F L = 2) (hF : IsField (K ⊗[F] L)) (a : K) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Fv K u ⊗[F] L, Algebra.norm (Fv K u) y = algebraMap K _ a)
    (hr : ∀ φ : K →+* ℝ, 0 < φ a) :
    ∃ y : K ⊗[F] L, Algebra.norm K y = a := by
  let _ := hF.toField
  have hd : Module.finrank K (K ⊗[F] L) = Module.finrank F L := Module.finrank_baseChange
  let t : (L ≃ₐ[F] L) → ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) := fun g => Algebra.TensorProduct.congr AlgEquiv.refl g
  have ht : Function.Injective t := fun g g' hg => AlgEquiv.ext fun x => one_tmul_inj (K := K) (by
    simpa [t] using DFunLike.congr_fun hg (1 ⊗ₜ x))
  have hc : Nat.card ((K ⊗[F] L) ≃ₐ[K] (K ⊗[F] L)) = Module.finrank K (K ⊗[F] L) := le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (by rw [hd, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_le_card_of_injective t ht)
  have := IsGalois.of_card_aut_eq_finrank K (K ⊗[F] L) hc
  have : Fact (Module.finrank F L).Prime := ⟨hp⟩
  exact ClassFieldsTheory.hasseNorm K (K ⊗[F] L) (isCyclic_of_prime_card (hc.trans hd)) a ha (fun u => by
      obtain ⟨y, hy⟩ := h u
      let ε := (Algebra.TensorProduct.cancelBaseChange F K (Fv K u) (Fv K u) L).symm
      exact ⟨ε y, by rw [Algebra.norm_eq_of_algEquiv, hy]⟩)
    fun φ => by
      letI := φ.toAlgebra
      refine ⟨algebraMap ℝ _ (Real.sqrt (φ a)), ?_⟩
      have e : Module.finrank ℝ (ℝ ⊗[K] (K ⊗[F] L)) = 2 := by rw [Module.finrank_baseChange, hd, h2]
      rw [Algebra.norm_algebraMap, e, Real.sq_sqrt (hr φ).le]
end hasse
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
variable [FiniteDimensional F L] [IsGalois F L]
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
section
open scoped TensorProduct
open scoped NumberField Topology Classical ENNReal
open MeasureTheory Filter Matrix Polynomial NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ scA aI)
noncomputable section
namespace UnitaryWhittaker.R.CMAdelicEmbedding
open SimpleTraceFormula SimpleTraceFormula.GeometricComparison SimpleTraceFormula.CyclicCentraliserAlgebra DefiniteUnitaryGroup.CyclicAlgebraConstruction DefiniteUnitaryGroup.HasseNormPrinciple
theorem ex_place {F : Type} [Field F] [NumberField F] (ψ : F →+* ℝ) : ∃ p : RP F, AutomorphicRepresentationsGL.reE p = ψ := by
  have hr : ComplexEmbedding.IsReal (Complex.ofRealHom.comp ψ) := by ext x; simp
  refine ⟨⟨InfinitePlace.mk (Complex.ofRealHom.comp ψ), InfinitePlace.isReal_mk_iff.2 hr⟩, ?_⟩
  ext a
  apply Complex.ofReal_injective
  change ((InfinitePlace.embedding_of_isReal _ a : ℝ) : ℂ) = _
  rw [InfinitePlace.embedding_of_isReal_apply, InfinitePlace.embedding_mk_eq_of_isReal hr]
  rfl
theorem scal_val {K : Type} [Field K] {n : ℕ} (g : GL (Fin n) K) (u : Kˣ) :
    (g * GeneralLinearGroup.scalar (Fin n) u).val = (u : K) • g.val := by
  ext i j
  simp [GeneralLinearGroup.scalar, Matrix.scalar_apply, mul_comm]
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {σ : L ≃ₐ[F] L} {m n : ℕ} {T N : Finset (Pl F)} {wI : RP F ≃ CP L}
end UnitaryWhittaker.R.CMAdelicEmbedding
end
end
