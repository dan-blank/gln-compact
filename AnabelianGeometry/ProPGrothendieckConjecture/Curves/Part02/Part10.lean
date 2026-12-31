import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part02
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part24
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part19
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.SplitPrime.MapsToPGroups
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part04

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {x : F}
theorem c4_res (H : dsC v D L x) : ∃ S : Set F, S.Finite ∧ ∀ σ : F →+* F, (∀ a ∈ S, σ a = a) → (∀ c : Qb p, ‖c‖ ≤ 1 → v (σ (algebraMap _ _ c) - algebraMap _ _ c) < 1) →
    ∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1 := by
  obtain ⟨n, f, q, f1, q1, h⟩ := H.exists_finite_model_of_chart
  refine ⟨_, (Set.finite_range f).insert x, fun σ s c a m l => ?_⟩
  have ad : ∀ {a b}, v a < 1 → v b < 1 → v (a + b) < 1 := fun h k => (H.hv _ _).trans_lt (max_lt h k)
  have ml : ∀ {a b}, v a < 1 → v b ≤ 1 → v (a * b) < 1 := fun h k => by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) h k
  let M : Subring F :=
    { carrier := {a | v a ≤ 1 ∧ v (σ a - a) < 1}
      mul_mem' := fun {a b} h k => ⟨(abvValuationSubring v H.hv).mul_mem _ _ h.1 k.1, by
        convert ad (ad (ml h.2 k.2.le) (ml h.2 k.1)) (ml k.2 h.1) using 2
        rw [map_mul]; ring⟩
      one_mem' := by simp
      add_mem' := fun {a b} h k => ⟨(abvValuationSubring v H.hv).add_mem _ _ h.1 k.1, by
        convert ad h.2 k.2 using 2
        rw [map_add]; ring⟩
      zero_mem' := by simp
      neg_mem' := fun {a} h => ⟨by simpa using h.1, by rw [map_neg, ← neg_sub', v.map_neg]; exact h.2⟩ }
  have P : ∀ {a}, a ∈ integralPolynomialRing p x → a ∈ M := mem_of_mem_integralPolynomialRing (p := p) M (fun d e => And.intro ((H.hc d).trans_le e) (c d e)) (And.intro H.sm.1.2.1 (by simp [s x]))
  have dv : ∀ {q a}, isNormOneDenominator p v x q → v a ≤ 1 → q * a ∈ M → a ∈ M := fun {q a} d l m => ⟨l, by
    have k := (P (mem_integralPolynomialRing_of_isNormOneDenominator d)).2
    have e : v (σ q) = 1 := by
      rw [← H.vD d] at k ⊢
      simpa using H.hv.add_eq_right_of_lt v.map_neg k
    have := ad m.2 (ml k (show v (-a) ≤ 1 by simpa using l))
    rwa [map_mul, show σ q * σ a - q * a + (σ q - q) * -a = σ q * (σ a - a) by ring, map_mul, e, one_mul] at this⟩
  obtain ⟨q', d, b⟩ := H.den m l
  obtain ⟨r, r1, e⟩ := h _ b
  exact (dv d l (dv q1 (H.abs_le_one_of_isIntegral_polynomialRing b.2) (e ▸ sum_mem fun j _ => mul_mem (P (r1 j)) ⟨H.abs_le_one_of_isIntegral_polynomialRing (f1 j).2, by simp [s (f j)]⟩))).2
theorem c4_int (σ : F →+* F) {s : Set F} (h : ∀ a ∈ s, σ a ∈ s) {a : F} (m : IsIntegral (Subring.closure s) a) : IsIntegral (Subring.closure s) (σ a) :=
  d3_val.2 fun W e => d3_val.1 m (W.comap σ) fun b k => e (h b k)
theorem c4_lr {W} (w : IsSpecialFibrePoint₂ p v W) (σ : F →+* F) (g : padicAbsGaloisGroup p) (h1 : ∀ c, σ (algebraMap _ _ c) = algebraMap _ _ (g c)) (h2 : σ x = x) (h3 : ∀ a ∈ L, σ a ∈ L) (h4 : ∀ a, v a ≤ 1 → v (σ a - a) < 1) :
    ∀ a ∈ ModelLocalRing L x W, σ a ∈ ModelLocalRing L x W := fun a ⟨y, m, e, b, b1, b2, b3⟩ => by
  have k : ∀ a ∈ ModelChart L y, σ a ∈ ModelChart L y := fun a o => ⟨h3 a o.1, c4_int σ (by
    rintro _ (rfl | ⟨c, l, rfl⟩)
    · exact .inl (by rcases e with rfl | rfl <;> simp [h2])
    · exact .inr ⟨g c, (isom_bar g c).trans_le l, (h1 c).symm⟩) o.2⟩
  exact ⟨y, m, e, σ b, k b b1, (W.valuation.map_eq_of_sub_lt (b2.symm ▸ valuation_lt_one_of_abv_lt_one w (h4 b (abv_eq_one_of_valuation_eq_one w b2).le))).trans b2, map_mul σ a b ▸ k _ b3⟩
end
end ProPGrothendieck.CurveTowers.C
