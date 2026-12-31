import Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem norm_toV_le_one_iff (v : Pl F) (q : F) : ‖toV v q‖ ≤ 1 ↔ v.valuation F q ≤ 1 := by
  rw [← mem_int_iff, HeightOneSpectrum.mem_adicCompletionIntegers,
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; rfl
theorem int_of {q : F} (h : ∀ v : Pl F, ‖toV v q‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = q :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one F q fun v => (norm_toV_le_one_iff v q).1 (h v)
theorem poles (q : F) : {v : Pl F | ¬ ‖toV v q‖ ≤ 1}.Finite := by
  have := (algebraMap F (FiniteAdeleRing (𝓞 F) F) q).2
  refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((mem_int_iff _).1 h)
def eT : AddChar F Circle where
  toFun q := Circle.exp (2 * Real.pi * ((Algebra.trace ℚ F q : ℚ) : ℝ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Circle.exp_add]; congr 1; simp [mul_add]
theorem eT_eq_one {q : F} : eT q = 1 ↔ ∃ m : ℤ, Algebra.trace ℚ F q = m := by
  change Circle.exp _ = 1 ↔ _
  rw [Circle.exp_eq_one]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have : ((Algebra.trace ℚ F q : ℚ) : ℝ) = m := by
    apply mul_left_cancel₀ (a := 2 * Real.pi) (by positivity); rw [h]; ring
  exact_mod_cast this
theorem eT_int (a : 𝓞 F) : eT (a : F) = 1 := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (L := ℚ) a.isIntegral_coe)
  exact eT_eq_one.2 ⟨m, hm.symm⟩
theorem exists_den : ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ q : F, (∀ a : 𝓞 F, eT (q * a) = 1) → ∃ b : 𝓞 F, (b : F) = N * q := by
  classical
  let B := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) (S := F) B
  refine ⟨N, nonZeroDivisors.coe_ne_zero N, fun q h => ?_⟩
  choose c hc using hN
  choose m hm using fun i => eT_eq_one.1 (h (RingOfIntegers.basis F i))
  refine ⟨∑ i, m i • c i, ?_⟩
  conv_rhs => rw [← B.sum_repr q]
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : B.repr q i = m i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, integralBasis_apply]; exact hm i
  rw [this]
  have h2 : ((c i : 𝓞 F) : F) = (N : 𝓞 F) * B i := (hc i).trans (Algebra.smul_def _ _)
  simp [h2, Algebra.smul_def]; ring
variable [IsTotallyReal F]
def IsPrincipalPartApprox (v : Pl F) (x : Fv F v) (q : F) : Prop := ‖toV v q - x‖ ≤ 1 ∧ ∀ w, w ≠ v → ‖toV w q‖ ≤ 1
theorem exists_ap (v : Pl F) (x : Fv F v) : ∃ q, IsPrincipalPartApprox v x q := by
  classical
  obtain ⟨q, h1, -, h3⟩ := strong_approx (S0 := {v})
    (fun w => Pi.single (M := fun v => Fv F v) v x w.1) 0 ∅ one_pos
  have a := h1 ⟨v, Finset.mem_singleton_self v⟩
  simp only [Pi.single_eq_same] at a
  refine ⟨q, a, fun w hw => ?_⟩
  have b := h3 ⟨w, by simpa using hw⟩
  rwa [map_zero, sub_zero] at b
theorem ap_eq {v : Pl F} {x : Fv F v} {q q' : F} (h : IsPrincipalPartApprox v x q) (h' : IsPrincipalPartApprox v x q') : eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by
    by_cases e : w = v
    · subst e; simpa using norm_sub_le_of_le_local h.1 h'.1
    · simpa using norm_sub_le_of_le_local (h.2 w e) (h'.2 w e)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def psi (v : Pl F) : AddChar (Fv F v) Circle where
  toFun x := eT (-(exists_ap v x).choose)
  map_zero_eq_one' := by
    rw [ap_eq (exists_ap v 0).choose_spec (q' := 0) ⟨by simp, by simp⟩]; simp
  map_add_eq_mul' x y := by
    have hx := (exists_ap v x).choose_spec
    have hy := (exists_ap v y).choose_spec
    rw [ap_eq (exists_ap v (x + y)).choose_spec (q' := (exists_ap v x).choose + (exists_ap v y).choose)
      ⟨by convert norm_add_le_of_le_local hx.1 hy.1 using 2; rw [map_add]; ring,
        fun w hw => by rw [map_add]; exact norm_add_le_of_le_local (hx.2 w hw) (hy.2 w hw)⟩, neg_add, AddChar.map_add_eq_mul]
theorem psi_eq {v : Pl F} {x : Fv F v} {q : F} (h : IsPrincipalPartApprox v x q) : psi v x = eT (-q) :=
  by
  have := ap_eq (exists_ap v x).choose_spec h
  unfold psi
  rw [AddChar.coe_mk]; exact this
theorem psi_triv (v : Pl F) (x : Fv F v) (h : ‖x‖ ≤ 1) : psi v x = 1 := by
  rw [psi_eq (q := 0) ⟨by simpa using h, by simp⟩]; simp
theorem psi_cont (v : Pl F) : Continuous (psi v) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, psi_triv v (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem coe_prod {ι : Type} (s : Finset ι) (f : ι → Circle) : ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod Circle.coeHom f s
end LocalHarmonicAnalysis.WeilRepresentationPresentation
