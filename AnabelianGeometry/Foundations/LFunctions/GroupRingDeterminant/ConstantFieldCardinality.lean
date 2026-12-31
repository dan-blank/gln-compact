import AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.FoxDerivatives
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.InfiniteConstants
import AnabelianGeometry.Foundations.ModuliSpaces.TowerGroups.ConstantField
import AnabelianGeometry.Foundations.Valuations.FrobeniusElements.ConstantCount
import AnabelianGeometry.Foundations.GaloisRepresentations.ConjugateTwist.Conjugation
import AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConstantFieldCardinality
open HE FoxDerivatives
variable {K : Type} [Field K]
theorem below_act_eq₂ (g : GK K) (s : ClosureValuationSubring K) : below (act g s) = below s := by
  ext a; simp [below, act]
theorem inertiaOff_conj_mem (Z : ValuationSubringSet K) (g : GK K) (hg : g ∈ InertiaOff₂ Z) (h : GK K) : h * g * h⁻¹ ∈ InertiaOff₂ Z := by
  obtain ⟨s, ⟨s1, s2⟩, s3⟩ := hg
  refine ⟨act h s, ⟨fun e => s1 (eq_top_iff.2 fun a _ => ?_), by rwa [below_act_eq₂]⟩, ModTwoSections.inertAt_conj_act s3⟩
  have : h a ∈ act h s := e ▸ trivial
  simpa [act] using this
theorem fin (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) (V : ValuationSubring K) : {o : PlaceOrbitQuotient H | below o.out = V}.Finite := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have := H.quotient_finite_of_isOpen hH
  rcases Set.eq_empty_or_nonempty {o : PlaceOrbitQuotient H | below o.out = V} with h | ⟨o₀, h₀⟩
  · rw [h]; exact Set.finite_empty
  refine (Set.finite_range fun c : GK K ⧸ H => (Quot.mk _ (act c.out⁻¹ o₀.out) : PlaceOrbitQuotient H)).subset fun o ho => ?_
  obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj o₀.out o.out (h₀.trans ho.symm)
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
  refine ⟨(g⁻¹ : GK K), Eq.trans (Quot.sound ⟨h, h.2, ?_⟩) o.out_eq⟩
  have : ∀ (a b : GK K) u, act a (act b u) = act (a * b) u := fun a b u => by ext; rfl
  rw [e, this, ← hg]; simp
theorem cst {l p : ℕ} {ka : Type} [Field ka] [Algebra ka K] (hB : IsFunctionFieldCharPrimeToEll l p ka K) (H : Subgroup (GK K)) (hH : IsOpenGaloisSubgroup₂ H) : ∃ r, 1 ≤ r ∧
    Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧ (∀ g ∈ H, ∀ j, (∀ x ∈ kSet (K := K) p, g x = x ^ p ^ j) → r ∣ j) ∧
    ∃ F ∈ H, ∀ n, ∀ x ∈ kSet (K := K) p, (F ^ n) x = x ^ p ^ (r * n) := by
  obtain ⟨hp, -, _, _, hK⟩ := hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨r, hr, h1, F, hF, h2⟩ := LabelledCurveModuli.openSubgroupActsOnConstants_holds p ka K hp hK H hH
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  refine ⟨r, hr, ?_, fun g hg j hj => ?_, F, hF, fun n x hx => ?_⟩
  · rw [← cd r hr]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => ⟨fun h => by rw [← h2 x h.1, h.2 F hF], fun h => ⟨⟨r, hr, h⟩, fun g hg => h1 g hg x ⟨r, hr, h⟩ h⟩⟩)
  · obtain ⟨g', hg', e⟩ := LabelledCurveModuli.frobenius_on_constants_mod H r j ⟨F, hF, h2⟩ ⟨g, hg, hj⟩
    by_contra h
    have c := cd _ (Nat.pos_of_ne_zero fun e => h (Nat.dvd_of_mod_eq_zero e))
    have := Nat.finite_of_card_ne_zero (c ▸ pow_ne_zero _ hp.ne_zero)
    have := Nat.card_le_card_of_injective (Subtype.map (p := fun x : Cl K => x ^ p ^ r = x) (q := fun x => x ^ p ^ (j % r) = x) id fun x hx => by
      rw [id, ← e x ⟨r, hr, hx⟩, h1 g' hg' x ⟨r, hr, hx⟩ hx]) (Subtype.map_injective _ Function.injective_id)
    rw [c, cd r hr, Nat.pow_le_pow_iff_right hp.one_lt] at this
    exact absurd (Nat.mod_lt j hr) this.not_gt
  · induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, h2 x hx, ← pow_mul, ← pow_add, mul_add, mul_one, add_comm]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ConstantFieldCardinality
