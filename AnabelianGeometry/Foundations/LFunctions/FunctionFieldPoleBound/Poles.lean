import AnabelianGeometry.Foundations.Statements.PurityGLn.CosetSums
import AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.AugmentationRepresentation
import AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Part06
import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.LFunctionPoleBound
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues CongruenceComparison MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation
variable {l p d d' f : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {σ : Gal K l d} {τ : Gal K l d'} {S T : Finset (P ka K)}
  {A A' : Sat ka K (ProductFormulaTraceTheory.PadicAlgClosure₃ l)} {io : ProductFormulaTraceTheory.PadicAlgClosure₃ l →+* ℂ} {B B' Z Z' : Multiset (ProductFormulaTraceTheory.PadicAlgClosure₃ l)}
theorem bs [Finite ka] (hK : PadicSections.B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hp : p.Prime) (h : (p : K) = 0) : IsFunctionFieldCharPrimeToEll l p ka K ∧ ∃ f, Nat.card ka = p ^ f := by
  have : CharP ka p := (CharP.charP_iff_prime_eq_zero hp).2 ((algebraMap ka K).injective (by simpa using h))
  exact ⟨⟨hp, fun e => hl (e ▸ CharP.cast_eq_zero ka p), ‹_›, ‹_›, hK⟩, (CommonElement.card ka p).imp fun _ e => e.2⟩
theorem eq (h1 : 0 ∉ B) (h2 : 0 ∉ B') (h3 : 0 ∉ Z) (h4 : 0 ∉ Z') (h : ∀ n, 1 ≤ n → psm B' n - psm B n = psm Z' n - psm Z n) : B' + Z = Z' + B :=
  inj (by simp [*]) (by simp [*]) fun n hn => by rw [psm_add_eq, psm_add_eq]; linear_combination h n hn
theorem le (h1 : 0 ∉ B) (h2 : ∀ x ∈ B, x ∉ B') (h3 : 0 ∉ Z) (h4 : 0 ∉ Z') (h : ∀ n, 1 ≤ n → psm B' n - psm B n = psm Z' n - psm Z n) : B ≤ Z := by
  have e := eq (B' := B'.filter (· ≠ 0)) h1 (by simp) h3 h4 fun n hn => by
    rw [← h n hn]; congr 1
    conv_rhs => rw [← B'.filter_add_not (· ≠ 0), psm_add_eq]
    rw [left_eq_add]
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    rw [not_not.1 (Multiset.mem_filter.1 hy).2, zero_pow (by omega)]
  refine Multiset.le_iff_count.2 fun x => ?_
  by_cases k : x ∈ B
  · have := congrArg (Multiset.count x) e
    rw [Multiset.count_add, Multiset.count_add, Multiset.count_eq_zero.2 fun c => h2 x k (Multiset.mem_of_mem_filter c)] at this
    omega
  · simp [k]
theorem card_eq_of_trivialZeroRoots (hB : IsFunctionFieldCharPrimeToEll l p ka K) {V : P ka K} {a} (h : σ.HasFrobeniusRootsAt V a) : a.card = d := by
  rw [(iv_and_eq_charpoly_roots_of_rt hB h).2, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
theorem pb (hB : IsFunctionFieldCharPrimeToEll l p ka K) (h : IsPureOffSet σ S A io) {V} (hV : V ∉ S) (n : ℕ) : ‖io (psm (A V) n)‖ ≤ d := by
  simpa [← map_psm, card_eq_of_trivialZeroRoots hB (h.2 V hV).1] using bd (c := 1) ((A V).map io) (Multiset.forall_mem_map_iff.2 fun a ha => ((h.2 V hV).2 a ha).le) n
theorem ext (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hr : Nat.card ka = p ^ f) (hT : S ⊆ T) (h : ∀ V ∉ S, 0 ∉ A V) :
    ∃ D, 0 ∉ D ∧ ∀ n, 1 ≤ n → A.sn (B2.sS S) n = A.sn (B2.sS T) n + psm D n := by
  have z : ∀ V, 0 ∉ (if V ∈ S then 0 else A V) := fun V => by by_cases k : V ∈ S <;> simp [k, h]
  refine ⟨_, nzD (T := T) hB z, fun n hn => ?_⟩
  have F := finite_places_deg_dvd₃ hB hr hn
  rw [snf F, snf F, psD hB T z, ← Finset.sum_filter, show T.filter (·.deg ∣ n) = F.toFinset.filter (· ∈ T) by ext; simp [and_comm]]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib, mS]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases a : x ∈ S
  · simp [a, hT a, psm]
  · by_cases b : x ∈ T <;> simp [a, b]
end PadicSections.G.PurityGeneralLinear.LFunctionPoleBound
