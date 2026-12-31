import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.CoverExtension
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.ProfiniteExtensionGroup
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FrobeniusLifts.ConstantFieldCardinality
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageFamilies.Levels

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension IntermediateField Polynomial
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint ClosedProPSurfaceGroup)
open ProPGrothendieck.SenTheoryCharts (Qb)
section
variable (ga : GaussPoints₂) {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] {x z : L} (ht : Transcendental K x) {O : ValuationSubring K} {R : ValuationSubring L} (gs : LiesOverGaussPoint O x R)
  (h : ∀ u ∈ K⟮x, z⟯, u ∈ R → ∃ f : K⟮x⟯[X], (∀ i, (f.coeff i).1 ∈ R) ∧ u = aeval z f)
include ga ht gs h
theorem gm_ind (P : Subring L) (h1 : ∀ a ∈ O, algebraMap K L a ∈ P) (h2 : x ∈ P) (h3 : z ∈ P) (h4 : ∀ f : K[X], R.valuation (aeval x f) = 1 → aeval x f ∈ P → (aeval x f)⁻¹ ∈ P) :
    ∀ u ∈ K⟮x, z⟯, u ∈ R → u ∈ P := fun u a b => by
  obtain ⟨g1, g2, -⟩ := (ga K L x ht O).2 R gs
  have k : ∀ f : K[X], aeval x f ∈ R → aeval x f ∈ P := fun f m => aeval_eq_sum_range (p := f) x ▸ sum_mem fun i _ => Algebra.smul_def (f.coeff i) (x ^ i) ▸ mul_mem (h1 _ ((g1 f).1.1 m i)) (pow_mem h2 i)
  obtain ⟨f, c, rfl⟩ := h u a b
  refine aeval_eq_sum_range (p := f) z ▸ sum_mem fun i _ => mul_mem (show (f.coeff i).1 ∈ P from ?_) (pow_mem h3 i)
  obtain ⟨s, t, d, e, w⟩ := g2 _ (f.coeff i).2 (c i)
  exact w ▸ div_eq_mul_inv (aeval x s) _ ▸ mul_mem (k s d) (h4 t e (k t ((R.valuation_le_one_iff _).1 e.le)))
theorem valuation_sub_lt_one_of_isInertiaMap_adjoin (m : z ∈ R) (τ : L →+* L) (s : K → K) (e : ∀ a, τ (algebraMap K L a) = algebraMap K L (s a)) (i : IsInertiaMap O s) (tx : τ x = x) (tz : τ z = z) :
    ∀ u ∈ K⟮x, z⟯, u ∈ R → R.valuation (τ u - u) < 1 := fun u a b => by
  have v := R.valuation_le_one_iff
  refine (gm_ind ga ht gs h ⟨⟨⟨⟨{u | u ∈ R ∧ R.valuation (τ u - u) < 1}, fun {a b} s t => ⟨mul_mem s.1 t.1, ?_⟩⟩, one_mem _, by simp⟩, fun {a b} s t => ⟨add_mem s.1 t.1, ?_⟩, zero_mem _, by simp⟩,
    fun {a} s => ⟨neg_mem s.1, by rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]; exact s.2⟩⟩ (fun a m => ⟨(gs.1 a).2 m, ?_⟩) ⟨(v _).1 (by simpa using (gs.2 0 (zero_mem _)).le), by simp [tx]⟩ ⟨m, by simp [tz]⟩
    (fun f c d => ⟨(v _).1 (by simp [c]), ?_⟩) u a b).2
  · rw [show τ (a * b) - a * b = (τ a - a) * (τ b - b + b) + (τ b - b) * a by rw [map_mul]; ring]
    exact R.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le s.2 (R.valuation.map_add_le t.2.le ((v _).2 t.1))) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le t.2 ((v _).2 s.1))
  · rw [map_add, add_sub_add_comm]; exact R.valuation.map_add_lt s.2 t.2
  · rw [e, ← map_sub, ← aeval_C x]
    exact (((ga K L x ht O).2 R gs).1 _).2.2 fun k => by rw [coeff_C]; split_ifs; exacts [i a m, by simp]
  · generalize aeval x f = w at c d
    have w0 : w ≠ 0 := by rintro rfl; simp at c
    rw [map_inv₀, inv_sub_inv ((map_ne_zero τ).2 w0) w0, map_div₀, map_mul, R.valuation.map_eq_of_sub_lt (d.2.trans_eq c.symm), c, one_mul, div_one, Valuation.map_sub_swap]; exact d.2
end
end ProPGrothendieck.MarkedExtensions₂.M
