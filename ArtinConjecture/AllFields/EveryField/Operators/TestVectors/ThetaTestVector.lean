import ArtinConjecture.AllFields.EveryField.Operators.TestVectors.FormFamilies
import ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.BoundedFamilyForms
noncomputable section
open scoped Classical Pointwise
open Matrix Module Topology Function
namespace ArtinAllFields.EF.Op.TestVectors₂
open Ch ArtinAllFields.Cx Lc
open scoped ArtinAllFields.Cx.Tr
open Tr (off mem_off)
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad)
open ArtinSoluble.C.Rec (Pole)
open IsLocalRing (maximalIdeal)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ} [NeZero N]
  [Fact (7 ≤ p)] {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ] [Algebra (Witt p) Λ]
  {𝔰 : Stage Q K F} {A R B 𝒟 : Type} [CommRing A] [Algebra Λ A] [CommRing R] [Ring B] [Algebra R B] [AddCommGroup 𝒟] {u : P} {τ : 𝔰.Twist Λ A} {S : Set (Pl K)} {M : ℕ}
  {C : Submodule Λ A} {j : Z2 p →+* R} {J : Subgroup (GL (Fin N) (𝒦 u))} {σ H : GL (Fin N) (𝒦 u) → B} {t : (Af K)ˣ → A → Pole p ((F u).Idx N) → B}
open PartialKernel Filter
open Finsupp (liftAddHom)

variable (X : Side p K) {la : (Af K)ˣ → A} {ℓ : A →+ R}

include X in
theorem classFn_translates {Y : Type} (h : IsClassFn S la) (φ : ((Af K)ˣ → A) → Y) : IsClassFn S fun x => φ fun y => la (x / y) :=
  ⟨by simp only [div_eq_inv_mul]; exact (uniform X h).comp fun f => φ fun y => f y⁻¹, fun _ _ => by simp only [mul_div_right_comm, h.princ],
    fun _ _ k => by simp only [mul_div_right_comm, h.unram _ _ k]⟩

theorem isLocallyConstant_div_det (h : IsClassFn S la) (x) : IsLocallyConstant fun g => la (x / dt N 𝔰 u g) :=
  h.1.comp_continuous (continuous_const.div' ((𝔰.X.inc u).continuous.comp GeneralLinearGroup.continuous_det))

variable (N u τ) in
theorem isSetMeasure_ms_twist : IsSetMeasure Λ (ms (N := N) (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u)) := isSetMeasure_ms (F u) 𝔰.s (χ := psi 𝔰 τ.ψ u) (τ.unit u)

variable (ty : IsType J σ)
include ty

theorem IsType.isSchwartz_indicator₂ : IsSch .univ (Set.indicator J σ) := ⟨ty.smooth, .intro' ty.test.1 ty.test.isClopen.1 fun _ n => Set.indicator_of_notMem n _, Set.subset_univ _⟩

variable (cls : IsClassFn S la)
include cls

theorem muTest_eq (x a α) : muTest τ J σ la ℓ x a α = vectorValuedIntegral₂ (fun U => a * ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α) (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g)) := by
  have := vint_comp_eq_vint_map_measure ((isSetMeasure_ms_twist N u τ).dist α) (isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det (𝔰 := 𝔰) cls x)) (.mulLeft a)
  simp only [AddMonoidHom.coe_mulLeft] at this
  rw [← this, muTest]
  refine congrArg₂ vectorValuedIntegral₂ rfl ?_
  ext g b
  simp only [thetaVectorIntegrand, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_assoc]; rfl

variable (ℓ) in
theorem exists_terms (x) : ∃ (ι : Type) (_ : Fintype ι) (U : ι → _) (c : ι → A) (b : ι → B), (∀ i, Kron.IsTest .univ (U i)) ∧
    ∀ μ : _ → A, μ ∅ = 0 → vectorValuedIntegral₂ μ (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g)) = ∑ i, ℓ (c i * μ (U i)) • b i := by
  have s := isSch_wgt ℓ ty.isSchwartz_indicator₂ (isLocallyConstant_div_det (𝔰 := 𝔰) cls x)
  generalize (fun g => la (x / dt N 𝔰 u g)) = f at s
  choose g e using fun φ : s.finite.toFinset.erase 0 => s.finite.mem_toFinset.1 (Finset.mem_of_mem_erase φ.2)
  refine ⟨s.finite.toFinset.erase 0, inferInstance, _, f ∘ g, Set.indicator J σ ∘ g, fun φ => s.fibre (Finset.ne_of_mem_erase φ.2), fun μ z => ?_⟩
  rw [vint_eq_sum_fiber_of_mem z (s := s.finite.toFinset) (by simp), ← Finset.sum_erase (a := 0) s.finite.toFinset (by simp), ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun φ _ => (DFunLike.congr_fun (e φ) _).symm

variable (cts : ContinuousOnFG Λ ℓ)
include cts

theorem hasSum_mu [TopologicalSpace B] [DiscreteTopology B] {D : _ → A} {m : _ → A} (z : m ∅ = 0)
    (h : ∀ U, Kron.IsTest .univ U → FSum Λ (fun α => D α * ms (τ.𝔟 u) (F u) 𝔰.s (psi 𝔰 τ.ψ u) U α) (m U)) (x) :
    HasSum (fun α => muTest τ J σ la ℓ x (D α) α) (vectorValuedIntegral₂ m (thetaVectorIntegrand J σ ℓ fun g => la (x / dt N 𝔰 u g))) := by
  obtain ⟨ι, _, U, c, b, t, e⟩ := exists_terms (𝔰 := 𝔰) ℓ ty cls x
  rw [e m z]
  refine HasSum.congr_fun (hasSum_sum fun i _ => ?_) fun α => (muTest_eq ty cls x _ α).trans (e _ (mul_eq_zero_of_right _ ((isSetMeasure_ms_twist N u τ).dist α).empty))
  exact hasSum_map_of_fsum (familySum_linearMap (h _ (t i)) (.mulLeft Λ (c i))) (((smulAddHom R B).flip (b i)).comp ℓ) fun C fg => (cts C fg).imp fun n k a m => by simp [k a m]

end ArtinAllFields.EF.Op.TestVectors₂
