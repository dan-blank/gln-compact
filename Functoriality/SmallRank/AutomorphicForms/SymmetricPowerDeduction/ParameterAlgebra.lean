import Functoriality.SmallRank.Statements.SymmetricPowerDeduction.Conclusions
section
open Filter
namespace SymmetricPowerDeduction
namespace Loc
variable {l : Loc}
theorem mem_tensorParameter {φ ψ : l.Par} {x} : x ∈ tenP φ ψ ↔
    ∃ a ∈ φ, ∃ b ∈ ψ, x.1 ∈ l.ten a.1 b.1 ∧ x.2 = a.2 + b.2 := by
  simp only [tenP, Multiset.mem_bind, Multiset.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩; exact ⟨a, ha, b, hb, hc, rfl⟩
  · rintro ⟨a, ha, b, hb, hc, h⟩; exact ⟨a, ha, b, hb, x.1, hc, Prod.ext rfl h.symm⟩
@[simp] theorem tensorParameter_add (φ ψ χ : l.Par) : tenP φ (ψ + χ) = tenP φ ψ + tenP φ χ := by
  simp [tenP, Multiset.bind_add]
@[simp] theorem add_tensorParameter (φ ψ χ : l.Par) : tenP (φ + ψ) χ = tenP φ χ + tenP ψ χ := by
  simp [tenP]
@[simp] theorem tensorParameter_zero (φ : l.Par) : tenP φ 0 = 0 := by simp [tenP]
@[simp] theorem zero_tensorParameter (φ : l.Par) : tenP 0 φ = 0 := by simp [tenP]
theorem tensorParameter_bind {α} (φ : l.Par) (S : Multiset α) (f : α → l.Par) :
    tenP φ (S.bind f) = S.bind fun x => tenP φ (f x) := by
  induction S using Multiset.induction_on <;> simp [*]
theorem bind_tensorParameter {α} (φ : l.Par) (S : Multiset α) (f : α → l.Par) :
    tenP (S.bind f) φ = S.bind fun x => tenP (f x) φ := by
  induction S using Multiset.induction_on <;> simp [*]
theorem tensorParameter_sum {α} (φ : l.Par) (S : Finset α) (f : α → l.Par) :
    tenP φ (∑ x ∈ S, f x) = ∑ x ∈ S, tenP φ (f x) := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem tensorParameter_nsmul (φ ψ : l.Par) (n : ℕ) : tenP φ (n • ψ) = n • tenP φ ψ := by
  induction n <;> simp [*, succ_nsmul]
@[simp] theorem shift_add (x) (φ ψ : l.Par) : shift x (φ + ψ) = shift x φ + shift x ψ := by
  simp [shift]
@[simp] theorem shift_zero (φ : l.Par) : shift 0 φ = φ := by simp [shift]
@[simp] theorem shift_nil (x) : shift x (0 : l.Par) = 0 := by simp [shift]
theorem shift_shift (x y) (φ : l.Par) : shift x (shift y φ) = shift (y + x) φ := by
  simp [shift, add_assoc]
theorem shift_bind {α} (x) (S : Multiset α) (f : α → l.Par) :
    shift x (S.bind f) = S.bind fun a => shift x (f a) := by simp [shift, Multiset.map_bind]
theorem tensorParameter_shift (x) (φ ψ : l.Par) : tenP φ (shift x ψ) = shift x (tenP φ ψ) := by
  simp [tenP, shift, Multiset.map_bind, Multiset.bind_map, add_assoc]
theorem shift_tensorParameter (x) (φ ψ : l.Par) : tenP (shift x φ) ψ = shift x (tenP φ ψ) := by
  simp [tenP, shift, Multiset.map_bind, Multiset.bind_map, add_assoc, add_comm x]
@[simp] theorem dualParameter_add₂ (φ ψ : l.Par) : dualP (φ + ψ) = dualP φ + dualP ψ := by simp [dualP]
@[simp] theorem dualParameter_zero : dualP (0 : l.Par) = 0 := by simp [dualP]
theorem dualParameter_shift (x) (φ : l.Par) : dualP (shift x φ) = shift (-x) (dualP φ) := by
  simp [dualP, shift, add_comm]
@[simp] theorem parameterDim_add (φ ψ : l.Par) : parameterDim (φ + ψ) = parameterDim φ + parameterDim ψ := by simp [parameterDim]
@[simp] theorem parameterDim_zero : parameterDim (0 : l.Par) = 0 := by simp [parameterDim]
@[simp] theorem parameterDim_shift (x) (φ : l.Par) : parameterDim (shift x φ) = parameterDim φ := by simp [parameterDim, shift]
@[simp] theorem sup_add (φ ψ : l.Par) : sup (φ + ψ) = sup φ + sup ψ := by simp [sup]
@[simp] theorem sup_zero : sup (0 : l.Par) = 0 := by simp [sup]
theorem sup_shift (x) (φ : l.Par) : sup (shift x φ) = shift x (sup φ) := by
  simp [sup, shift, Multiset.map_bind, Multiset.bind_map, add_right_comm]
theorem sup_bind {α} (S : Multiset α) (f : α → l.Par) :
    sup (S.bind f) = S.bind fun a => sup (f a) := by simp [sup, Multiset.bind_assoc]
@[simp] theorem unr_add {φ ψ : l.Par} : Unr (φ + ψ) ↔ Unr φ ∧ Unr ψ := by
  simp [Unr, or_imp, forall_and]
@[simp] theorem unr_shift {x} {φ : l.Par} : Unr (shift x φ) ↔ Unr φ := by
  simp only [Unr, shift, Multiset.forall_mem_map_iff]
theorem unr_bind {α} {S : Multiset α} {f : α → l.Par} : Unr (S.bind f) ↔ ∀ a ∈ S, Unr (f a) := by
  simp only [Unr, Multiset.mem_bind]; aesop
@[simp] theorem sat_add (φ ψ : l.Par) : sat (φ + ψ) = sat φ + sat ψ := by simp [sat]
@[simp] theorem sat_zero : sat (0 : l.Par) = 0 := by simp [sat]
theorem sat_shift (hq : l.q ≠ 0) (x) (φ : l.Par) :
    sat (shift x φ) = (sat φ).map (· * (l.q : ℂ) ^ (-(x : ℂ))) := by
  simp only [sat, shift, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a _ => ?_
  rw [mul_assoc, ← Complex.cpow_add _ _ (by exact_mod_cast hq)]; push_cast; ring_nf
@[simp] theorem parameterLFactorInv_add (φ ψ : l.Par) (s) : ParameterLFactorInv (φ + ψ) s = ParameterLFactorInv φ s * ParameterLFactorInv ψ s := by
  simp [ParameterLFactorInv]
@[simp] theorem parameterEpsilon_add (φ ψ : l.Par) (s) : parameterEpsilon (φ + ψ) s = parameterEpsilon φ s * parameterEpsilon ψ s := by simp [parameterEpsilon]
@[simp] theorem parameterLFactorInv_zero₂ (s) : ParameterLFactorInv (0 : l.Par) s = 1 := by simp [ParameterLFactorInv]
@[simp] theorem parameterEpsilon_zero (s) : parameterEpsilon (0 : l.Par) s = 1 := by simp [parameterEpsilon]
theorem parameterLFactorInv_shift (x : ℝ) (φ : l.Par) (s) : ParameterLFactorInv (shift x φ) s = ParameterLFactorInv φ (s + x) := by
  simp [ParameterLFactorInv, shift, add_assoc, add_comm (x : ℂ)]
theorem parameterEpsilon_shift (x : ℝ) (φ : l.Par) (s) : parameterEpsilon (shift x φ) s = parameterEpsilon φ (s + x) := by
  simp [parameterEpsilon, shift, add_assoc, add_comm (x : ℂ)]

namespace Laws
variable (H : l.Laws)
include H
theorem one_tensorParameter (φ : l.Par) : tenP {(l.one, 0)} φ = φ := by
  simp only [tenP, H.oneTensor, Multiset.singleton_bind, Multiset.map_singleton, zero_add]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem tensorParameter_one (φ : l.Par) : tenP φ {(l.one, 0)} = φ := by rw [H.tensorComm₂, H.one_tensorParameter]
theorem dim_pos (a) : 0 < l.dim a := (H.len_pos a).trans (H.len_le a)
theorem dim_tensorParameter (φ ψ : l.Par) : parameterDim (tenP φ ψ) = parameterDim φ * parameterDim ψ := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih =>
    rw [← Multiset.singleton_add, add_tensorParameter, parameterDim_add, ih, parameterDim_add, add_mul]; congr 1
    induction ψ using Multiset.induction_on with
    | empty => simp
    | cons b ψ ih' =>
      have := H.dimTensor a.1 b.1
      simp only [tenP, parameterDim, Multiset.singleton_bind, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_bind, Multiset.map_map, Function.comp_def, Multiset.sum_bind, H.dimTensor]
      rw [Multiset.sum_map_mul_left]
theorem parameterDim_dualParameter (φ : l.Par) : parameterDim (dualP φ) = parameterDim φ := by simp [parameterDim, dualP, H.dim_dual]
theorem dualParameter_dualParameter (φ : l.Par) : dualP (dualP φ) = φ := by simp [dualP, H.dual_dual]
theorem dual_tensorParameter (φ ψ : l.Par) : dualP (tenP φ ψ) = tenP (dualP φ) (dualP ψ) := by
  simp [dualP, tenP, Multiset.map_bind, Multiset.bind_map, ← H.dual_tensor₂, add_comm]
theorem card_le_parameterDim (φ : l.Par) : φ.card ≤ parameterDim φ := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons a φ ih => have := H.dim_pos a.1; simp [parameterDim] at ih ⊢; omega
theorem card_unr {φ : l.Par} (h : Unr φ) : φ.card = parameterDim φ := by
  rw [parameterDim, Multiset.map_congr rfl fun a ha => (H.unr_dim _ (h a ha)).1]; simp
theorem one_mem (a) : l.one ∈ l.ten (l.dual a) a := by
  apply H.frob a l.one a
  have := H.tensorParameter_one {(a, 0)}
  simp [tenP] at this
  obtain ⟨c, hc, e⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_singleton_self _ :
    (a, (0 : ℝ)) ∈ (l.ten a l.one).map fun c => (c, (0 : ℝ)))
  cases e; exact hc
theorem unramified_tensorParameter {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) : Unr (tenP φ ψ) := fun x hx => by
  obtain ⟨a, ha, b, hb, e, -⟩ := mem_tensorParameter.1 hx
  obtain ⟨c, e', hc, -⟩ := H.unramifiedTensor₂ _ _ (h a ha) (h' b hb)
  rw [e', Multiset.mem_singleton] at e; rwa [e]
theorem unramified_dualParameter {φ : l.Par} (h : Unr φ) : Unr (dualP φ) := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx; exact (H.unr_dual _ (h a ha)).1
theorem sup_of_len {φ : l.Par} (h : ∀ a ∈ φ, l.len a.1 = 1) : sup φ = φ := by
  rw [sup, Multiset.bind_congr (g := fun a => {a}) fun a ha => by simp [h a ha, H.cuspidalPart_eq_self _ (h a ha)]]
  exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)
theorem sup_unr {φ : l.Par} (h : Unr φ) : sup φ = φ := H.sup_of_len fun a ha =>
  le_antisymm ((H.unr_dim _ (h a ha)).1 ▸ H.len_le _) (H.len_pos _)
theorem satakeClass_tensorParameter (hq : l.q ≠ 0) {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) :
    sat (tenP φ ψ) = (sat φ).bind fun α => (sat ψ).map (α * ·) := by
  simp only [sat, tenP, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def]
  refine Multiset.bind_congr fun a ha => ?_
  rw [← Multiset.bind_singleton]
  refine Multiset.bind_congr fun b hb => ?_
  obtain ⟨c, e', -, hc⟩ := H.unramifiedTensor₂ _ _ (h a ha) (h' b hb)
  rw [e', Multiset.map_singleton, hc]; push_cast
  rw [neg_add, Complex.cpow_add _ _ (by exact_mod_cast hq)]; congr 1; ring
theorem trPow_satake_tensorParameter (hq : l.q ≠ 0) {φ ψ : l.Par} (h : Unr φ) (h' : Unr ψ) (k) :
    DirichletSeriesPositivity.trPow (sat (tenP φ ψ)) k = DirichletSeriesPositivity.trPow (sat φ) k * DirichletSeriesPositivity.trPow (sat ψ) k := by
  rw [H.satakeClass_tensorParameter hq h h']
  simp [DirichletSeriesPositivity.trPow, Multiset.map_bind, Multiset.sum_bind, mul_pow, Multiset.sum_map_mul_left,
    Multiset.sum_map_mul_right]
theorem sat_dual {φ : l.Par} (h : Unr φ) : sat (dualP φ) = (sat φ).map (·⁻¹) := by
  simp only [sat, dualP, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a ha => ?_
  rw [(H.unr_dual _ (h a ha)).2, mul_inv, Complex.cpow_neg _ (a.2 : ℂ)]; simp
theorem norm_sat (hq : 0 < l.q) {φ : l.Par} (h : Unr φ) {α} (hα : α ∈ sat φ) :
    ∃ a ∈ φ, ‖α‖ = l.q ^ (-a.2) := by
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hα
  refine ⟨a, ha, ?_⟩
  rw [norm_mul, (H.unr_dim _ (h a ha)).2, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq]; simp
theorem stable_sat (hq : 0 < l.q) {φ : l.Par} (h : Unr φ)
    (e : φ.map (fun a => (a.1, -a.2)) = φ) : DirichletSeriesPositivity.Stable (sat φ) := by
  unfold DirichletSeriesPositivity.Stable
  conv_rhs => rw [← e]
  simp only [sat, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun a ha => ?_
  have h1 := (H.unr_dim _ (h a ha)).2
  have : ((l.q : ℂ) ^ (-(a.2 : ℂ))) = ((l.q ^ (-a.2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hq.le]; simp
  rw [map_mul, mul_inv, this, Complex.conj_ofReal, ← this, ← Complex.inv_eq_conj h1, inv_inv,
    Complex.cpow_neg]; simp
end Laws
end Loc
end SymmetricPowerDeduction
end
section
open Filter
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable (W : AutomorphicData)

structure IfNice : Prop where
  nice_zero : ∀ K, Nice (0 : W.Fam K)
  nice_add : ∀ {K} {φ ψ : W.Fam K}, Nice φ → Nice ψ → Nice (φ + ψ)
  nice_shift : ∀ {K} {φ : W.Fam K} (x : ℝ), Nice φ → Nice (shiftFamily x φ)
  nice_ind : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) {φ : W.Fam K} (N : ℕ), (∀ w, parameterDim (φ w) = N) →
    (∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) → Nice φ → Nice (InduceFamily h φ)
  meroFuncEq_zero : ∀ K, HasMeromorphicFunctionalEq (0 : W.Fam K)
  meroFuncEq_add : ∀ {K} {φ ψ : W.Fam K}, HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq ψ → HasMeromorphicFunctionalEq (φ + ψ)
  meroFuncEq_shift : ∀ {K} {φ : W.Fam K} (x : ℝ), HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq (shiftFamily x φ)
  meroFuncEq_ind : ∀ {F K : TotallyRealSubfield} (h : F ≤ K) {φ : W.Fam K} (N : ℕ), (∀ w, parameterDim (φ w) = N) →
    (∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) → HasMeromorphicFunctionalEq φ → HasMeromorphicFunctionalEq (InduceFamily h φ)
  lam_fin : ∀ {K} {φ ψ : W.Fam K} {f g : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
    IsLam φ 1 f → IsLam ψ 1 g → (∀ v : TotallyRealFieldFinitePlace K, φ (.inl v) = ψ (.inl v)) →
    ∀ s, f s * ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (φ (.inr v)) s = g s * ∏ v : TotallyRealFieldInfinitePlace K, ParameterLFactorInv (ψ (.inr v)) s
  lam_mul : ∀ {K} {φ ψ : W.Fam K} {f g k : ℂ → ℂ}, Differentiable ℂ f → Differentiable ℂ g →
    Differentiable ℂ k → IsLam φ 1 f → IsLam ψ 1 g → IsLam (φ + ψ) 1 k → ∀ s, k s = f s * g s

structure IfReal : Prop where
  ps_add : ∀ {K} (φ ψ : W.Fam K) v, realPlaceExponents (φ + ψ) v = realPlaceExponents φ v + realPlaceExponents ψ v
  ps_shift : ∀ {K} (φ : W.Fam K) (x : ℝ) v, realPlaceExponents (shiftFamily x φ) v = (realPlaceExponents φ v).map (· + (x : ℂ))
  psTensor : ∀ {K} (φ ψ : W.Fam K) v,
    realPlaceExponents (tensorFamily₂ φ ψ) v = (realPlaceExponents φ v).bind fun p => (realPlaceExponents ψ v).map (p + ·)
  card_ps : ∀ {K} (φ : W.Fam K) v, (realPlaceExponents φ v).card = parameterDim (φ (.inr v))
  ps_stable : ∀ {K} (ρ : W.Cusp K) v,
    (realPlaceExponents (W.par ρ) v).map (fun p => -starRingEnd ℂ p) = realPlaceExponents (W.par ρ) v
  inG : ∀ {K n lam v₀}, (2 * n + 1).Prime → Dv v₀ 2 → (∀ v, Spread 1 (lam v)) →
    ∀ τ ∈ W.T K n lam v₀, InRegularSelfDualClass (2 * n + 1) τ ∧ ∀ v, realPlaceExponents (W.par τ) v = symmetricWeights (lam v)
  temp : ∀ {K m} {τ : W.Cusp K}, Odd m → InRegularSelfDualClass m τ → ∀ v, IsTemperedAt τ v

def CuspidalBaseChangeExists₂ : Prop := ∀ {F K : TotallyRealSubfield} (h : F ≤ K) (m : ℕ) (τ : W.Cusp F), m.Prime → Odd m → InRegularSelfDualClass m τ →
  ∃ τ' : W.Cusp K, W.par τ' = RestrictFamily h (W.par τ)
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData

def HoldsCodiscretely (p : ℂ → Prop) : Prop := ∀ z, ∀ᶠ s in 𝓝[≠] z, p s
theorem HoldsCodiscretely.and {p q} (h : HoldsCodiscretely p) (h' : HoldsCodiscretely q) : HoldsCodiscretely fun s => p s ∧ q s := fun z => (h z).and (h' z)
theorem HoldsCodiscretely.mono {p q : ℂ → Prop} (h : HoldsCodiscretely p) (h' : ∀ s, p s → q s) : HoldsCodiscretely q :=
  fun z => (h z).mono h'
theorem HoldsCodiscretely.of_all {p : ℂ → Prop} (h : ∀ s, p s) : HoldsCodiscretely p := fun _ => .of_forall h
theorem HoldsCodiscretely.ex {p} (h : HoldsCodiscretely p) : ∃ s, p s := (h 0).exists
theorem holdsCodiscretely_ne_zero_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∃ s, f s ≠ 0) : HoldsCodiscretely fun s => f s ≠ 0 := by
  intro z
  have ha : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  rcases (hf.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · obtain ⟨s, hs⟩ := h
    exact absurd (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ z) h0 (Set.mem_univ s)) hs
  · exact h0
theorem ext_half {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (x₀ : ℝ)
    (h : HoldsCodiscretely fun s => x₀ < s.re → f s = g s) (s) : f s = g s := by
  have h1 : ∀ᶠ s in 𝓝[≠] ((x₀ + 1 : ℝ) : ℂ), x₀ < s.re :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
  have := ((h _).and h1).mono fun s hs => hs.1 hs.2
  exact congrFun (AnalyticOnNhd.eq_of_frequently_eq (fun x _ => hf.analyticAt x)
    (fun x _ => hg.analyticAt x) this.frequently) s
namespace Loc
variable {l : Loc}
theorem parameterLFactorInv_sum₂ {α} (S : Finset α) (f : α → l.Par) (s) :
    ParameterLFactorInv (∑ a ∈ S, f a) s = ∏ a ∈ S, ParameterLFactorInv (f a) s := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem parameterEpsilon_sum {α} (S : Finset α) (f : α → l.Par) (s) :
    parameterEpsilon (∑ a ∈ S, f a) s = ∏ a ∈ S, parameterEpsilon (f a) s := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem dualParameter_sum {α} (S : Finset α) (f : α → l.Par) :
    dualP (∑ a ∈ S, f a) = ∑ a ∈ S, dualP (f a) := by
  classical induction S using Finset.induction_on <;> simp [*]
theorem Laws.diff_L (H : l.Laws) (φ : l.Par) :
    Differentiable ℂ (ParameterLFactorInv φ) ∧ HoldsCodiscretely fun s => ParameterLFactorInv φ s ≠ 0 := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨by unfold ParameterLFactorInv; simp, .of_all (by simp)⟩
  | cons a φ ih =>
    have e : ParameterLFactorInv (a ::ₘ φ) = fun s => l.Linv a.1 (s + a.2) * ParameterLFactorInv φ s := by
      ext s; simp [ParameterLFactorInv]
    have d : Differentiable ℂ fun s => l.Linv a.1 (s + a.2) :=
      (H.L_diff a.1).1.comp (differentiable_id.add_const _)
    obtain ⟨s, hs⟩ := (H.L_diff a.1).2
    rw [e]
    exact ⟨d.mul ih.1, ((holdsCodiscretely_ne_zero_of_differentiable d ⟨s - a.2, by simpa using hs⟩).and ih.2).mono
      fun s h => mul_ne_zero h.1 h.2⟩
theorem Laws.diff_eps (H : l.Laws) (φ : l.Par) :
    Differentiable ℂ (parameterEpsilon φ) ∧ ∀ s, parameterEpsilon φ s ≠ 0 := by
  induction φ using Multiset.induction_on with
  | empty => exact ⟨by unfold parameterEpsilon; simp, by simp⟩
  | cons a φ ih =>
    have e : parameterEpsilon (a ::ₘ φ) = fun s => l.eps a.1 (s + a.2) * parameterEpsilon φ s := by
      ext s; simp [parameterEpsilon]
    rw [e]
    exact ⟨((H.eps_diff a.1).1.comp (differentiable_id.add_const _)).mul ih.1,
      fun s => mul_ne_zero ((H.eps_diff a.1).2 _) (ih.2 s)⟩
end Loc

variable {W : AutomorphicData} {F K : TotallyRealSubfield}
theorem two_le_qv₂ (v : TotallyRealFieldFinitePlace K) : 2 ≤ qv v := by
  have h0 : qv v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : qv v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega
theorem residueCard_cast_ne_zero₇ (v : TotallyRealFieldFinitePlace K) : (qv v : ℂ) ≠ 0 := by have := two_le_qv₂ v; norm_cast; omega
theorem trPow_add (a b : Multiset ℂ) (k) : DirichletSeriesPositivity.trPow (a + b) k = DirichletSeriesPositivity.trPow a k + DirichletSeriesPositivity.trPow b k := by
  simp [DirichletSeriesPositivity.trPow]
theorem tr_add (φ ψ : W.Fam K) : tr (φ + ψ) = tr φ + tr ψ := by
  ext v k; simp [tr, trPow_add]
theorem AutomorphicData.HasPartialEulerProduct.uniq {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z z'} (h : HasPartialEulerProduct c S s z) (h' : HasPartialEulerProduct c S s z') : z = z' := by
  obtain ⟨y, a, rfl⟩ := h; obtain ⟨y', a', rfl⟩ := h'; rw [a.unique a']
theorem AutomorphicData.HasPartialEulerProduct.ne {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z) : z ≠ 0 := by
  obtain ⟨y, -, rfl⟩ := h; exact Complex.exp_ne_zero _
theorem AutomorphicData.HasPartialEulerProduct.add {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z z'} (h : HasPartialEulerProduct c S s z) (h' : HasPartialEulerProduct c' S s z') :
    HasPartialEulerProduct (c + c') S s (z * z') := by
  obtain ⟨y, a, rfl⟩ := h; obtain ⟨y', a', rfl⟩ := h'
  refine ⟨y + y', ?_, (Complex.exp_add _ _).symm⟩
  convert a.add a' using 2
  simp [term]; ring
theorem eul_zero (S : Finset (Pl K)) (s) : HasPartialEulerProduct 0 S s 1 :=
  ⟨0, by convert hasSum_zero using 2; simp [term], by simp⟩
theorem AutomorphicData.HasPartialEulerProduct.congr {c c' : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z)
    (e : ∀ v, Sum.inl v ∉ S → c v = c' v) : HasPartialEulerProduct c' S s z := by
  obtain ⟨y, a, rfl⟩ := h
  refine ⟨y, ?_, rfl⟩
  convert a using 1
  ext x; simp [term, e x.1.1 x.1.2]
theorem tr_shift (H : LocalFacts W) (x : ℝ) (φ : W.Fam K) (v k) :
    tr (shiftFamily x φ) v k = tr φ v k * (qv v : ℂ) ^ (-((k : ℂ) * x)) := by
  have hq : (W.loc K (.inl v)).q ≠ 0 := by rw [H.q_eq]; exact_mod_cast residueCard_cast_ne_zero₇ v
  simp only [tr, shiftFamily, sat_shift hq, DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow,
    Multiset.sum_map_mul_right, H.q_eq]
  rw [← Complex.cpow_nat_mul]; simp
theorem eul_shift (H : LocalFacts W) (x : ℝ) (φ : W.Fam K) {S s z} :
    HasPartialEulerProduct (tr (shiftFamily x φ)) S s z ↔ HasPartialEulerProduct (tr φ) S (s + x) z := by
  have : term (tr (shiftFamily x φ)) S s = term (tr φ) S (s + x) := by
    ext y; simp only [term, tr_shift H]
    rw [mul_assoc, ← Complex.cpow_add _ _ (residueCard_cast_ne_zero₇ _)]; push_cast; ring_nf
  simp [HasPartialEulerProduct, this]

theorem AutomorphicData.IsLam.add {φ ψ : W.Fam K} {P Q f g} (h : IsLam φ P f) (h' : IsLam ψ Q g) :
    IsLam (φ + ψ) (P * Q) (f * g) := by
  filter_upwards [h, h'] with S ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨max x y, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hx s (lt_of_le_of_lt (le_max_left _ _) hs)
  obtain ⟨z', a', b'⟩ := hy s (lt_of_le_of_lt (le_max_right _ _) hs)
  refine ⟨z * z', tr_add φ ψ ▸ a.add a', ?_⟩
  simp only [Pi.add_apply, Pi.mul_apply, parameterLFactorInv_add, Finset.prod_mul_distrib]
  linear_combination (g s * ∏ v ∈ S, ParameterLFactorInv (ψ v) s) * b + P s * z * b'
theorem AutomorphicData.IsLam.shift (H : LocalFacts W) {φ : W.Fam K} {P f} (x : ℝ) (h : IsLam φ P f) :
    IsLam (shiftFamily x φ) (fun s => P (s + x)) fun s => f (s + x) := by
  filter_upwards [h] with S ⟨y, hy⟩
  refine ⟨y - x, fun s hs => ?_⟩
  obtain ⟨z, a, b⟩ := hy (s + x) (by simp; linarith)
  exact ⟨z, (eul_shift H x φ).2 a, by simpa [shiftFamily, parameterLFactorInv_shift] using b⟩
theorem AutomorphicData.IsEps.add {φ ψ : W.Fam K} {e e'} (h : IsEps φ e) (h' : IsEps ψ e') :
    IsEps (φ + ψ) (e * e') := by
  filter_upwards [h, h'] with S a b s
  simp [a s, b s, Finset.prod_mul_distrib]
theorem AutomorphicData.IsEps.shift {φ : W.Fam K} {e} (x : ℝ) (h : IsEps φ e) :
    IsEps (shiftFamily x φ) fun s => e (s + x) := by
  filter_upwards [h] with S a s
  simp [a, shiftFamily, parameterEpsilon_shift]
theorem ne_ex {P : ℂ → ℂ} (h : P ≠ 0) : ∃ s, P s ≠ 0 := Function.ne_iff.1 h
theorem differentiable_comp_add_const_complex {f : ℂ → ℂ} (h : Differentiable ℂ f) (x : ℂ) : Differentiable ℂ fun s => f (s + x) :=
  h.comp (differentiable_id.add_const _)
end SymmetricPowerDeduction
end
section
open Filter Topology
namespace SymmetricPowerDeduction
open Loc AutomorphicData
variable {W : AutomorphicData} {F K : TotallyRealSubfield}

theorem mem_above' {h : F ≤ K} {v w} : w ∈ above h v ↔ below h w = v := by simp [above]
open Classical in
noncomputable def pre (h : F ≤ K) (S : Finset (Pl F)) : Finset (Pl K) := S.biUnion (above h)
theorem mem_pre {h : F ≤ K} {S w} : w ∈ pre h S ↔ below h w ∈ S := by simp [pre, mem_above']
theorem tendsto_pre (h : F ≤ K) : Tendsto (pre h) atTop atTop := by
  classical
  refine tendsto_atTop.2 fun T => ?_
  filter_upwards [eventually_ge_atTop (T.image (below h))] with S hS w hw
  exact mem_pre.2 (hS (Finset.mem_image_of_mem _ hw))
theorem prod_pre (h : F ≤ K) (S) (g : Pl K → ℂ) :
    ∏ v ∈ S, ∏ w ∈ above h v, g w = ∏ w ∈ pre h S, g w := by
  classical
  rw [pre, Finset.prod_biUnion]
  intro a _ b _ hab
  refine Finset.disjoint_left.2 fun w h1 h2 => hab ?_
  rw [← mem_above'.1 h1, ← mem_above'.1 h2]
theorem ev_out {p : TotallyRealFieldFinitePlace K → Prop} (h : ∀ᶠ v in cofinite, p v) :
    ∀ᶠ S : Finset (Pl K) in atTop, ∀ v, Sum.inl v ∉ S → p v := by
  classical
  filter_upwards [eventually_ge_atTop ((Set.Finite.toFinset h).image Sum.inl)] with S hS v hv
  by_contra hp
  exact hv (hS (Finset.mem_image_of_mem _ ((Set.Finite.mem_toFinset _).2 hp)))

theorem trPow_bind {α} (S : Multiset α) (f : α → Multiset ℂ) (k) :
    DirichletSeriesPositivity.trPow (S.bind f) k = (S.map fun a => DirichletSeriesPositivity.trPow (f a) k).sum := by
  simp [DirichletSeriesPositivity.trPow, Multiset.map_bind, Multiset.sum_bind]
theorem trPow_sat_sum {α} {l : Loc} (S : Finset α) (f : α → l.Par) (k) :
    DirichletSeriesPositivity.trPow (sat (∑ a ∈ S, f a)) k = ∑ a ∈ S, DirichletSeriesPositivity.trPow (sat (f a)) k := by
  classical induction S using Finset.induction_on with
  | empty => simp [DirichletSeriesPositivity.trPow]
  | insert a S ha ih => simp [ha, ih, trPow_add]

theorem good_pre (H : FieldFacts) (h : F ≤ K) {φ : W.Fam K}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) : ∀ᶠ S in atTop,
    ∀ w, Sum.inl w ∉ pre h S → placeRamificationIdx h w = 1 ∧ Unr (φ (.inl w)) :=
  (tendsto_pre h).eventually (ev_out ((H.unram h).and u))
theorem eventually_unramified_dualFamily (H : LocalFacts W) {φ : W.Fam K}
    (u : ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (φ (.inl w))) :
    ∀ᶠ w : TotallyRealFieldFinitePlace K in cofinite, Unr (dualFamily₂ φ (.inl w)) := u.mono fun _ a => (H.laws _ _).unramified_dualParameter a
end SymmetricPowerDeduction
end
section
open NumberField IsDedekindDomain Cardinal
namespace SymmetricPowerDeduction

theorem exists_padicComplexIso (l : ℕ) (hl : l.Prime) : ∃ ι : PrimeWithPadicComplexIso, ι.l = l := by
  haveI : Fact l.Prime := ⟨hl⟩
  have h1 : #ℚ_[l] ≤ 𝔠 := by
    refine (Cardinal.mk_quotient_le).trans ((Cardinal.mk_subtype_le _).trans ?_)
    simp
  have h2 : #(PadicAlgCl l) ≤ 𝔠 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[l] _).trans (max_le h1 aleph0_le_continuum)
  have h3 : 𝔠 ≤ #(PadicAlgCl l) := (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans
    (Cardinal.mk_le_of_injective (algebraMap ℚ_[l] (PadicAlgCl l)).injective)
  have h4 : #(PadicAlgCl l) = #ℂ := by rw [Cardinal.mk_complex]; exact le_antisymm h2 h3
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl l) (L := ℂ)
    (aleph0_lt_continuum.trans_le h3) (Cardinal.eq.1 h4)
  exact ⟨⟨l, ⟨hl⟩, e⟩, rfl⟩

theorem exists_liesOverRationalPrime (K : TotallyRealSubfield) (p : ℕ) (hp : p.Prime) : ∃ v : TotallyRealFieldFinitePlace K, Dv v p := by
  have hne : Ideal.span {(p : 𝓞 K.K)} ≠ ⊤ := by
    intro h
    have := congrArg Ideal.absNorm h
    rw [Ideal.absNorm_span_natCast, Ideal.absNorm_top] at this
    have h0 : Module.finrank ℤ (𝓞 K.K) ≠ 0 := Module.finrank_pos.ne'
    exact hp.one_lt.ne' ((pow_eq_one_iff_left h0).1 this)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  have hp' : (p : 𝓞 K.K) ∈ M := hle (Ideal.subset_span rfl)
  refine ⟨⟨M, hM.isPrime, fun h => ?_⟩, hp'⟩
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at hp'; exact hp.ne_zero hp'
theorem not_liesOverRationalPrime_and_of_coprime {K : TotallyRealSubfield} (v : TotallyRealFieldFinitePlace K) {p q : ℕ} (h : p.Coprime q) : ¬ (Dv v p ∧ Dv v q) := by
  rintro ⟨h1, h2⟩
  obtain ⟨a, b, e⟩ : IsCoprime (p : 𝓞 K.K) q := Nat.Coprime.cast h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
    (e ▸ add_mem (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)))
@[simp] theorem mem_above {F K : TotallyRealSubfield} (h : F ≤ K) {v w} : w ∈ above h v ↔ below h w = v := by
  simp [above]
@[simp] theorem below_inl {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldFinitePlace K) :
    below h (.inl w) = .inl (finitePlaceBelow h w) := rfl
@[simp] theorem below_inr {F K : TotallyRealSubfield} (h : F ≤ K) (w : TotallyRealFieldInfinitePlace K) :
    below h (.inr w) = .inr (w.comap (incl h)) := rfl
theorem finite_liesOverRationalPrime (K : TotallyRealSubfield) (p : ℕ) (hp : p ≠ 0) : {v : TotallyRealFieldFinitePlace K | Dv v p}.Finite := by
  have : Ideal.span {(p : 𝓞 K.K)} ≠ 0 := by simpa using hp
  refine (Ideal.finite_factors this).subset fun v hv => ?_
  exact Ideal.dvd_span_singleton.2 hv
theorem rk_pos {F K : TotallyRealSubfield} (h : F ≤ K) : 0 < rk F K :=
  Nat.div_pos (by
    have := F.fd; have := K.fd
    exact IntermediateField.finrank_le_of_le_right (show F.K ≤ K.K from h)) Module.finrank_pos

theorem Spread.mono {n L L' : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) (hL : L' ≤ L) :
    Spread L' lam := ⟨h.1, h.2.1, fun ε a b => le_trans (by exact_mod_cast hL) (h.2.2 ε a b)⟩

theorem Spread.gap {n L : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) {p p' : ℂ} (hp : p ∈ symmetricWeights lam)
    (hp' : p' ∈ symmetricWeights lam) (hne : p ≠ p') : (L : ℝ) ≤ ‖p - p'‖ := by
  classical
  have one : ∀ (i) (s : ℤ), s = 1 ∨ s = -1 → (L : ℤ) ≤ |s * lam i| := fun i s hs => by
    have := h.2.2 (Pi.single i s) (fun j => by by_cases e : j = i <;> simp [e, Pi.single_apply]; omega)
      (fun e => by have := congrFun e i; simp at this; omega)
    simpa [Pi.single_apply] using this
  have two : ∀ (i j) (s t : ℤ), s = 1 ∨ s = -1 → t = 1 ∨ t = -1 → s * lam i ≠ t * lam j →
      (L : ℤ) ≤ |s * lam i - t * lam j| := fun i j s t hs ht hn => by
    by_cases e : i = j
    · subst e
      have := one i 1 (Or.inl rfl)
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp at hn this ⊢ <;>
        first | omega | (rw [le_abs]; omega)
    · have := h.2.2 (Pi.single i s + Pi.single j (-t)) (fun k => by
          by_cases e1 : k = i <;> by_cases e2 : k = j <;> simp [e1, e2, Pi.single_apply, e, Ne.symm e]
            <;> omega)
        (fun e' => by have := congrFun e' i; simp [Pi.single_apply, e] at this; omega)
      simpa [Pi.single_apply, add_mul, Finset.sum_add_distrib, sub_eq_add_neg] using this
  have key : ∀ p ∈ symmetricWeights lam, p = ((0 : ℤ) : ℂ) ∨
      ∃ (i : Fin n) (s : ℤ), (s = 1 ∨ s = -1) ∧ p = ((s * lam i : ℤ) : ℂ) := fun p hp => by
    simp only [symmetricWeights, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_map] at hp
    rcases hp with rfl | ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
    · simp
    · exact .inr ⟨i, 1, by simp, by simp⟩
    · exact .inr ⟨i, -1, by simp, by simp⟩
  have fin : ∀ a b : ℤ, (L : ℤ) ≤ |a - b| → (L : ℝ) ≤ ‖(a : ℂ) - b‖ := fun a b e => by
    rw [← Int.cast_sub, Complex.norm_intCast]; exact_mod_cast e
  rcases key p hp with rfl | ⟨i, s, hs, rfl⟩ <;> rcases key p' hp' with rfl | ⟨j, t, ht, rfl⟩
  · exact absurd rfl hne
  · exact fin _ _ (by simpa using one j t ht)
  · exact fin _ _ (by simpa using one i s hs)
  · exact fin _ _ (two i j s t hs ht fun e => hne (by rw [e]))
end SymmetricPowerDeduction
end
section
open Complex
namespace SymmetricPowerDeduction.GlobalParameters₂

noncomputable def ps1 : RI × ℝ → Multiset ℂ
  | (.inl c, x) => {x + c.2 * I}
  | (.inr c, x) => {x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2, x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2}
theorem pset_toRealWeilRep (φ : Multiset (RI × ℝ)) : DirichletSeriesPositivity.holomorphicExponents (toRealWeilRep φ) = φ.bind ps1 := by
  induction φ using Multiset.induction_on with
  | empty => simp [DirichletSeriesPositivity.holomorphicExponents, toRealWeilRep]
  | cons a φ ih =>
    rw [Multiset.cons_bind, ← ih]
    rcases a with ⟨c | c, x⟩ <;>
      simp only [DirichletSeriesPositivity.holomorphicExponents, toRealWeilRep, ps1, Multiset.filterMap_cons, Sum.getLeft?_inl, Sum.getRight?_inl,
        Sum.getLeft?_inr, Sum.getRight?_inr,
        Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, Multiset.map_add,
        Multiset.map_singleton, Multiset.map_zero, Multiset.insert_eq_cons] <;>
      (try simp only [← Multiset.singleton_add]) <;> abel

end SymmetricPowerDeduction.GlobalParameters₂
end
section
open Complex Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F : TotallyRealSubfield}

theorem ps_eq (φ : W.Fam K) (v) : realPlaceExponents φ v = (reP φ v).bind ps1 := pset_toRealWeilRep _
theorem eq_of_realParameter_eq {φ ψ : W.Fam K} {v} (h : reP φ v = reP ψ v) : φ (.inr v) = ψ (.inr v) :=
  Multiset.map_injective (fun a b e => by
    simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e; exact Prod.ext e.1 e.2) h
theorem exists_nodup_int_symmetricWeights {n L : ℕ} {lam : Fin n → ℕ} (h : Spread L lam) :
    ∃ M : Multiset ℤ, M.Nodup ∧ symmetricWeights lam = M.map (↑) := by
  refine ⟨0 ::ₘ (Finset.univ.val.map (fun i => (lam i : ℤ)) +
    Finset.univ.val.map fun i => -(lam i : ℤ)), ?_, by
    simp only [symmetricWeights, Multiset.map_cons, Multiset.map_add, Multiset.map_map, Function.comp_def,
      Int.cast_neg, Int.cast_natCast, Int.cast_zero]⟩
  have hp := h.2.1
  have inj := h.1.injective
  rw [Multiset.nodup_cons, Multiset.nodup_add]
  refine ⟨?_, Finset.univ.nodup.map fun i j e => inj (by simpa using e),
    Finset.univ.nodup.map fun i j e => inj (by simpa using e), ?_⟩
  · simp only [Multiset.mem_add, Multiset.mem_map, not_or, not_exists, not_and]
    exact ⟨fun i _ => by have := hp i; omega, fun i _ => by have := hp i; omega⟩
  · rw [Multiset.disjoint_left]
    simp only [Multiset.mem_map]
    rintro a ⟨i, -, rfl⟩ ⟨j, -, e⟩
    have := hp i; have := hp j; omega

end SymmetricPowerDeduction.GlobalParameters₂
end
section
namespace SymmetricPowerDeduction.Ex
open Loc
noncomputable def realLoc : Loc :=
  { Irr := RI, dim := RI.dim, one := .inl (false, 0), dual := RI.dual, ten := RI.realWeilTensorDecomposition, cu := id,
    len := fun _ => 1, unr := fun _ => False, ev := fun _ => 1, q := 1, Linv := RI.RealWeilLFactorInv,
    eps := fun _ _ => 1 }

theorem D_pos (k : ℕ+) (t : ℝ) : RI.D k t = {.inr (k, t)} := by simp [RI.D]; rfl
theorem D_zero (t : ℝ) : RI.D 0 t = {.inl (false, t), .inl (true, t)} := by simp [RI.D]
theorem realWeilD_tensor_character (k : ℕ) (t : ℝ) (e u) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inl (e, u))) = RI.D k (t + u) := by
  unfold RI.D; split_ifs
  · simp [RI.realWeilTensorDecomposition]
  · cases e <;> simp [RI.realWeilTensorDecomposition]
    exact Multiset.pair_comm _ _
theorem realWeilD_tensor_twoDim (k : ℕ) (t : ℝ) (l : ℕ+) (u) : (RI.D k t).bind (RI.realWeilTensorDecomposition · (.inr (l, u)))
    = RI.D (k + l) (t + u) + RI.D ((k : ℤ) - (l : ℕ)).natAbs (t + u) := by
  rcases k with _ | k
  · simp [D_zero, RI.realWeilTensorDecomposition, D_pos]
  · simp [RI.D, RI.realWeilTensorDecomposition]
theorem tensor_comm₂ (a b : RI) : a.realWeilTensorDecomposition b = b.realWeilTensorDecomposition a := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    simp [RI.realWeilTensorDecomposition, add_comm, Bool.xor_comm]
  congr 1; omega
theorem four (f : ℕ → Multiset RI) (a b c : ℕ) :
    f (a + b + c) + f (((a + b : ℕ) : ℤ) - c).natAbs + (f (((a : ℤ) - b).natAbs + c)
      + f (((((a : ℤ) - b).natAbs : ℕ) : ℤ) - c).natAbs)
    = f (a + b + c) + (f ((a : ℤ) + b - c).natAbs + f ((a : ℤ) - b + c).natAbs
      + f (-(a : ℤ) + b + c).natAbs) := by
  rw [add_assoc, add_assoc (f _) (f _) (f _)]
  congr 2
  rcases le_total a b with h | h
  · rw [add_comm]; congr 2 <;> omega
  · congr 2 <;> omega
theorem ll (a b) : RI.realWeilTensorDecomposition (.inl a) (.inl b) = {.inl (xor a.1 b.1, a.2 + b.2)} := rfl
theorem lr (a b) : RI.realWeilTensorDecomposition (.inl a) (.inr b) = {.inr (b.1, a.2 + b.2)} := rfl
theorem rl (a b) : RI.realWeilTensorDecomposition (.inr a) (.inl b) = {.inr (a.1, a.2 + b.2)} := rfl
theorem rr (a b) : RI.realWeilTensorDecomposition (.inr a) (.inr b) = RI.D (a.1 + b.1) (a.2 + b.2)
    + RI.D (((a.1 : ℕ) : ℤ) - (b.1 : ℕ)).natAbs (a.2 + b.2) := rfl
theorem tensor_assoc₂ (a b c : RI) : (a.realWeilTensorDecomposition b).bind (RI.realWeilTensorDecomposition · c) = (b.realWeilTensorDecomposition c).bind (RI.realWeilTensorDecomposition · a) := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    rcases c with ⟨e'', t''⟩ | ⟨k'', t''⟩ <;>
    simp only [ll, lr, rl, rr, Multiset.singleton_bind, Multiset.add_bind, realWeilD_tensor_character, realWeilD_tensor_twoDim,
      show t' + t'' + t = t + t' + t'' by ring]
  · cases e <;> cases e' <;> cases e'' <;> rfl
  · congr 2 <;> omega
  · congr 2 <;> omega
  · have a := four (RI.D · (t + t' + t'')) k k' k''
    have b := four (RI.D · (t + t' + t'')) k' k'' k
    rw [a, b, ← add_rotate (RI.D (Int.natAbs _) _)]
    congr 2
    · omega
    · congr 2 <;> omega
    · congr 2; omega
theorem mem_D {k t c} (h : c ∈ RI.D k t) : (k = 0 ∧ ∃ e, c = .inl (e, t)) ∨
    ∃ l : ℕ+, (l : ℕ) = k ∧ c = .inr (l, t) := by
  unfold RI.D at h; split_ifs at h with hk
  · exact .inr ⟨_, rfl, by simpa using h⟩
  · exact .inl ⟨by omega, by simp at h; rcases h with h | h <;> exact ⟨_, h⟩⟩
theorem D_mem {k : ℕ} {l : ℕ+} (h : k = l) (t) : Sum.inr (l, t) ∈ RI.D k t := by simp [h, D_pos]
theorem frob (a b c : RI) (h : c ∈ a.realWeilTensorDecomposition b) : b ∈ a.dual.realWeilTensorDecomposition c := by
  rcases a with ⟨e, t⟩ | ⟨k, t⟩ <;> rcases b with ⟨e', t'⟩ | ⟨k', t'⟩ <;>
    simp only [ll, lr, rl, rr, Multiset.mem_singleton, Multiset.mem_add] at h
  · subst h; cases e <;> cases e' <;> simp [RI.dual, ll]
  · subst h; simp [RI.dual, lr]
  · subst h; cases e' <;> simp [RI.dual, rr, D_zero]
  · rcases h with h | h <;> rcases mem_D h with ⟨h0, e, rfl⟩ | ⟨l, hl, rfl⟩
    · have := k.pos; omega
    · simp only [RI.dual, Sum.map_inr, rr, neg_add_cancel_left, Multiset.mem_add]
      exact .inr (D_mem (by omega) _)
    · have : k = k' := PNat.eq (by omega)
      simp [RI.dual, rl, this]
    · simp only [RI.dual, Sum.map_inr, rr, neg_add_cancel_left, Multiset.mem_add]
      rcases le_total (k : ℕ) k' with h | h
      exacts [.inl (D_mem (by omega) _), .inr (D_mem (by omega) _)]
theorem D_dual (k t) : (RI.D k t).map RI.dual = RI.D k (-t) := by
  unfold RI.D; split_ifs <;> simp [RI.dual]
theorem D_dim (k t) : ((RI.D k t).map RI.dim).sum = 2 := by
  unfold RI.D; split_ifs <;> simp [RI.dim]
theorem sup_id (φ : realLoc.Par) : sup φ = φ := by
  simp only [sup, realLoc, Multiset.range_succ, Multiset.range_zero]
  simp; exact (Multiset.bind_singleton φ id).trans (Multiset.map_id φ)

theorem laws : realLoc.Laws where
  tensorComm₂ φ ψ := by
    rw [tenP, tenP, Multiset.bind_bind]
    simp only [realLoc, tensor_comm₂, add_comm]
  tensorAssoc₂ φ ψ χ := by
    simp only [tenP, Multiset.bind_assoc, Multiset.bind_map]
    refine Multiset.bind_congr fun a _ => Multiset.bind_congr fun b _ => ?_
    rw [Multiset.bind_bind]
    refine Multiset.bind_congr fun c _ => ?_
    have := congrArg (Multiset.map fun x => (x, a.2 + b.2 + c.2)) (tensor_assoc₂ a.1 b.1 c.1)
    simp only [Multiset.map_bind, tensor_comm₂ _ a.1] at this
    simpa only [realLoc, add_assoc, tensor_comm₂ _ a.1] using this
  oneTensor := by rintro (a | a) <;> simp [realLoc, ll, lr] <;> rfl
  dimTensor := by rintro (a | a) (b | b) <;> simp [realLoc, ll, lr, rl, rr, D_dim] <;> rfl
  dim_one := rfl
  dual_one := by simp [realLoc, RI.dual]
  dual_dual := by rintro (a | a) <;> simp [realLoc, RI.dual]
  dim_dual := by rintro (a | a) <;> rfl
  dual_tensor₂ := by
    rintro (a | a) (b | b) <;> simp [realLoc, ll, lr, rl, rr, D_dual] <;>
      simp [RI.dual, ll, lr, rl, rr, add_comm]
  frob := frob
  len_pos _ := le_rfl
  len_le := by rintro (a | a) <;> simp [realLoc, RI.dim]
  length_cuspidalPart _ := rfl
  cuspidalPart_eq_self _ _ := rfl
  supTensor φ ψ := by simp only [sup_id]
  sup_dual φ := by simp only [sup_id]
  L_diff := by
    rintro (a | a)
    · refine ⟨Complex.differentiable_Gammaℝ_inv.comp (by fun_prop), 1 - a.2 * Complex.I, ?_⟩
      refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_); simp; positivity
    · refine ⟨?_, 1 - a.2 * Complex.I, inv_ne_zero ?_⟩
      · have : Differentiable ℂ fun s : ℂ => (Complex.Gammaℂ s)⁻¹ := by
          simp only [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
          exact Complex.differentiable_Gammaℝ_inv.mul
            (Complex.differentiable_Gammaℝ_inv.comp (by fun_prop))
        exact this.comp (by fun_prop)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        refine mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
          (Complex.Gammaℝ_ne_zero_of_re_pos ?_) <;> simp <;> positivity
  eps_diff _ := ⟨differentiable_const _, fun _ => one_ne_zero⟩
  gam φ s := by simp only [sup_id]
  unr_dim _ h := h.elim
  unramifiedTensor₂ _ _ h := h.elim
  unr_dual _ h := h.elim
end SymmetricPowerDeduction.Ex
end
section
open Complex Filter
namespace SymmetricPowerDeduction.GlobalParameters₂
open Loc AutomorphicData
variable {W : AutomorphicData} {K F E : TotallyRealSubfield}

theorem residueCard_pos₈ (v : TotallyRealFieldFinitePlace K) : 0 < qv v :=
  Nat.pos_of_ne_zero fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

end SymmetricPowerDeduction.GlobalParameters₂
end
