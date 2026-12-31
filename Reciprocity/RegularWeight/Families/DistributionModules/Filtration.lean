import Reciprocity.RegularWeight.Families.DistributionModules.TorusConjugation
import Reciprocity.RegularWeight.Families.DistributionModules.DoubleCosetContraction
import Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Reciprocity.RegularWeight.Families.Distributions.TorsionCokernel
import Reciprocity.RegularWeight.Families.Distributions.WeightedDegrees
section

noncomputable section
namespace PhiModuleTheory.D.DistributionModuleFiltration
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicLimitSum PhiModuleTheory.D.KernelModuleAction

variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) (𝔪 : Ideal A) {B : Type} [CommRing B]
  [Algebra A B] {J : Type} (deg : J → ℕ) {K : Δ → J → J → B}

def filtrationIdeal (i : ℕ) (j : J) : Ideal B :=
  Ideal.span {algebraMap A B ϖ ^ (i - deg j)} ⊔ (𝔪 ^ i).map (algebraMap A B)

def filt (i : ℕ) : Submodule A (J → B) where
  carrier := {μ | ∀ j, μ j ∈ filtrationIdeal ϖ 𝔪 deg i j}
  add_mem' ha hb j := Ideal.add_mem _ (ha j) (hb j)
  zero_mem' _ := zero_mem _
  smul_mem' a μ h j := by
    rw [Pi.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (h j)

variable {ϖ 𝔪 deg}

theorem qId_anti {i i' : ℕ} (h : i ≤ i') (j : J) : filtrationIdeal ϖ 𝔪 deg i' j ≤ filtrationIdeal (B := B) ϖ 𝔪 deg i j :=
  sup_le_sup (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega)))
    (Ideal.map_mono (Ideal.pow_le_pow_right h))

theorem fil_anti : Antitone (filt (B := B) ϖ 𝔪 deg) := fun _ _ h _ hμ j => qId_anti h j (hμ j)

theorem pow_le_qId (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) (j : J) :
    Ideal.span {algebraMap A B ϖ} ^ i ≤ filtrationIdeal ϖ 𝔪 deg i j := by
  rw [Ideal.span_singleton_pow]
  refine le_sup_of_le_right ((Ideal.span_singleton_le_iff_mem ((𝔪 ^ i).map (algebraMap A B))).mpr ?_)
  rw [← map_pow]
  exact Ideal.mem_map_of_mem _ (Ideal.pow_mem_pow hK.mem i)

theorem term_mem (hK : Ker A Δ ϖ 𝔪 B J deg K) {i : ℕ} {μ : J → B} (hμ : μ ∈ filt ϖ 𝔪 deg i)
    (δ : Δ) (j l : J) : K δ j l * μ l ∈ filtrationIdeal ϖ 𝔪 deg i j := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (hμ l)
  rw [← hyz, mul_add]
  refine Ideal.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right (Ideal.mul_mem_left _ _ hz))
  rw [Ideal.mem_span_singleton] at hy ⊢
  have hk := Ideal.mem_span_singleton.mp (hK.wt δ j l)
  exact (pow_dvd_pow _ (by omega : i - deg j ≤ (deg l - deg j) + (i - deg l))).trans
    (by rw [pow_add]; exact mul_dvd_mul hk hy)

theorem fil_stab (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) (δ : Δ) (μ : J → B) (hμ : μ ∈ filt ϖ 𝔪 deg i) :
    distributionActionHom hK δ μ ∈ filt ϖ 𝔪 deg i := fun j => by
  have := hK.cpl
  rw [distributionActionHom_apply]
  obtain ⟨S, -, hSL⟩ := isLimSum_nsum (row_null hK δ j μ) i
  have h := (filtrationIdeal ϖ 𝔪 deg i j).sub_mem
    (Submodule.sum_mem (filtrationIdeal ϖ 𝔪 deg i j) (t := S) (f := fun l => K δ j l * μ l)
      fun l _ => term_mem hK hμ δ j l) (pow_le_qId hK i j hSL)
  rw [sub_sub_cancel] at h
  exact h

theorem fil_fin (hK : Ker A Δ ϖ 𝔪 B J deg K) (i : ℕ) : Finite ((J → B) ⧸ filt (B := B) ϖ 𝔪 deg i) := by
  have hT : Finite {j // deg j < i} :=
    ((hK.lev i).subset fun j (hj : deg j < i) => hj.le).to_subtype
  have := hK.fin i
  let ψ : (J → B) →ₗ[A] ({j // deg j < i} → B ⧸ (𝔪 ^ i).map (algebraMap A B)) :=
    LinearMap.pi fun t => (Ideal.Quotient.mkₐ A _).toLinearMap ∘ₗ LinearMap.proj t.1
  have hker : LinearMap.ker ψ ≤ filt ϖ 𝔪 deg i := fun μ hμ j => by
    by_cases hj : deg j < i
    · have h1 := congr_fun (LinearMap.mem_ker.mp hμ) ⟨j, hj⟩
      have h2 : μ j ∈ (𝔪 ^ i).map (algebraMap A B) := by
        simpa [ψ, Ideal.Quotient.eq_zero_iff_mem] using h1
      exact Submodule.mem_sup_right h2
    · refine Submodule.mem_sup_left ?_
      rw [show i - deg j = 0 by omega, pow_zero, Ideal.span_singleton_one]
      exact Submodule.mem_top
  have h3 : Finite ((J → B) ⧸ LinearMap.ker ψ) :=
    Finite.of_injective (fun x => ((LinearMap.quotKerEquivRange ψ x : LinearMap.range ψ) :
      {j // deg j < i} → B ⧸ (𝔪 ^ i).map (algebraMap A B)))
      fun a b h => (LinearMap.quotKerEquivRange ψ).injective (Subtype.ext h)
  refine Finite.of_surjective (Submodule.factor hker) fun y => ?_
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

def distributionModuleOfKernel (hK : Ker A Δ ϖ 𝔪 B J deg K) : ProfiniteCoefficientModule A Δ where
  X := J → B
  act := distributionActionHom hK
  F := filt ϖ 𝔪 deg
  anti := fil_anti
  stab := fil_stab hK
  fin := fil_fin hK

theorem isDistributionModule_dmod (hK : Ker A Δ ϖ 𝔪 B J deg K) :
    IsDistributionModule ϖ 𝔪 deg K (distributionModuleOfKernel hK) (LinearEquiv.refl A (J → B)) :=
  ⟨fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩

end PhiModuleTheory.D.DistributionModuleFiltration
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries PhiModuleTheory.D.AdicLimitSum PhiModuleTheory.D.DistributionModuleFiltration

theorem exists_distributionModule : DistributionModuleExists := fun A _ Δ _ ϖ 𝔪 B _ _ J deg K hK =>
  ⟨distributionModuleOfKernel hK, LinearEquiv.refl A (J → B), isDistributionModule_dmod hK⟩

theorem mapK : KernelChangeOfCoefficients := by
  intro A _ Δ _ ϖ 𝔪 B B' _ _ _ _ φ J deg K hK hc hf
  refine ⟨hK.lev, hc, hK.mem, hf, fun δ j l => ?_, fun j l => ?_, fun δ δ' j l => ?_⟩
  · have := span_map φ.toRingHom (deg l - deg j) (hK.wt δ j l)
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes] using this
  · obtain ⟨h1, h2⟩ := hK.one j l
    exact ⟨fun h => by simp only [h1 h, map_one], fun h => by simp only [h2 h, map_zero]⟩
  · have := isLimSum_map₂ φ.toRingHom (hK.mul δ δ' j l)
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, map_mul] using this

theorem subQ : SubQ := by
  intro A Δ _ _ M S h
  refine ⟨⟨S.subtype, fun δ v => rfl, fun i => ⟨i, fun v hv => hv⟩⟩,
    ⟨S.mkQ, fun δ v => rfl, fun i => ⟨i, fun v hv => ⟨v, hv, rfl⟩⟩⟩,
    Subtype.val_injective, Submodule.mkQ_surjective S, ?_, fun i => ⟨i, fun v hv => hv⟩,
    fun i => ⟨i, fun w hw => ?_⟩⟩
  · show LinearMap.range S.subtype = LinearMap.ker S.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  · obtain ⟨v, hv, rfl⟩ := hw
    exact ⟨v, hv, rfl⟩

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D.KernelRowComposition
open ChangeOfWeight.TateRestrictedSeries

variable {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B]
  {J P β : Type} (ev : J → P → B) [IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B]

theorem rows_comp [Fintype β] {a : P → P} {W : P → β → β → B} {K : J × β → J × β → B}
    (hK : ∀ x, IsNull (Ideal.span {algebraMap A B ϖ}) (K x)) (hR : Repr (algebraMap A B ϖ) ev a W K)
    {f : P → β → B} {T : J × β → B} (hT : Rows ϖ ev f T) :
    Rows ϖ ev (fun p b' => ∑ b, W p b' b * f (a p) b) (fun y => pair ϖ T (fun x => K x y)) := by
  refine ⟨AdicSumInterchange.isNull_col_sums (F := fun x y => T x * K x y) (AdicSumInterchange.prod_null hT.1 hK), fun p b' => ?_⟩
  show IsLimSum _ (fun l => pair ϖ T (fun x => K x (l, b')) * ev l p) (∑ b, W p b' b * f (a p) b)
  have hF : IsNull (Ideal.span {algebraMap A B ϖ})
      (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p)) :=
    AdicPairingComposition.isNull_mul_kernel_mul hT.1 (fun x => AdicSumInterchange.null_slice (hK x) b') (fun l => ev l p)
  have hD := isLimSum_nsum hF
  have hrow : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun x => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun l => T x * (K x (l, b') * ev l p)))
      (adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p))) :=
    AdicSumInterchange.isLimSum_row_adicSum (F := fun x l => T x * (K x (l, b') * ev l p)) hF hD
  have hcol : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun l => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun x => T x * (K x (l, b') * ev l p)))
      (adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun q : (J × β) × J => T q.1 * (K q.1 (q.2, b') * ev q.2 p))) :=
    AdicSumInterchange.isLimSum_col_adicSum (F := fun x l => T x * (K x (l, b') * ev l p)) hF hD
  have e1 : (fun x => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun l => T x * (K x (l, b') * ev l p))) =
      fun x : J × β => T x * (W p b' x.2 * ev x.1 (a p)) := funext fun x => by
    rw [nsum_mul_left_of_isNull (NullFamilyRows.null_mul (AdicSumInterchange.null_slice (hK x) b') _),
      nsum_eq_of_isNull_of_isLimSum (NullFamilyRows.null_mul (AdicSumInterchange.null_slice (hK x) b') _) (hR p x.1 x.2 b')]
  rw [e1] at hrow
  have hfin : IsLimSum (Ideal.span {algebraMap A B ϖ})
      (fun q : J × β => T (q.1, q.2) * (W p b' q.2 * ev q.1 (a p))) (∑ b, W p b' b * f (a p) b) :=
    AdicSumInterchange.lim_fin (G := fun j b => T (j, b) * (W p b' b * ev j (a p)))
      (L := fun b => W p b' b * f (a p) b) fun b => by
        have := (hT.2 (a p) b).mul_left (W p b' b)
        convert this using 1
        ext l; ring
  have e2 : (fun l => pair ϖ T (fun x => K x (l, b')) * ev l p) =
      fun l => adicSum₂ (Ideal.span {algebraMap A B ϖ}) (fun x => T x * (K x (l, b') * ev l p)) :=
    funext fun l => by
      unfold pair
      rw [mul_comm, ← nsum_mul_left_of_isNull (NullFamilyRows.null_mul hT.1 _)]
      congr 1; ext x; ring
  rw [e2, ← hrow.unique hfin]
  exact hcol

end PhiModuleTheory.D.KernelRowComposition
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.TateRestrictedSeries

namespace KernelNullFamily

theorem ker_null {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {ϖ : A} {𝔪 : Ideal A} {B : Type}
    [CommRing B] [Algebra A B] {J : Type} {deg : J → ℕ} {K : Δ → J → J → B}
    (hK : Ker A Δ ϖ 𝔪 B J deg K) (δ : Δ) (x : J) :
    IsNull (Ideal.span {algebraMap A B ϖ}) (K δ x) := fun k =>
  (hK.lev (deg x + k)).subset fun l hl => by
    simp only [Set.mem_ofPred_eq] at hl ⊢
    by_contra h
    apply hl
    have := hK.wt δ x l
    rw [← Ideal.span_singleton_pow] at this
    exact Ideal.pow_le_pow_right (by omega) this

end KernelNullFamily

theorem annK : AnnihilatorProperties := by
  intro A _ Δ _ ϖ 𝔪 B _ _ _ J P β _ deg ev K M ε hK hM hid
  have := hK.cpl
  refine ⟨fun 𝒱 => ?_, fun 𝒱 h𝒱 x hx f r hr hf T hT => ?_, fun δ a W hR 𝒱 𝒱' h𝒱 h𝒱' x hx => ?_⟩
  · refine ⟨{ carrier := AnnihilatorDistributions ϖ ev M ε 𝒱, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }, rfl, ?_⟩
    · intro x y hx hy f hf T hT
      rw [map_add, NullFamilyRows.pair_add_right ϖ hT.1, hx f hf T hT, hy f hf T hT, add_zero]
    · intro f _ T _
      rw [map_zero]
      exact NullFamilyRows.pair_zero_right ϖ T
    · intro c x hx f hf T hT
      rw [map_smul, NullFamilyRows.pair_smul_right_algebraMap ϖ hT.1, hx f hf T hT, mul_zero]
    · intro r x hr hx f hf T hT
      have := hx f hf T hT
      rw [map_smul, NullFamilyRows.pair_smul_right_algebraMap ϖ hT.1] at this
      exact (mul_eq_zero.mp this).resolve_left hr
  · exact AdicPairingComposition.pair_eq_zero_of_smul_mem_span ϖ ev hid (ε x) 𝒱 h𝒱 (fun g hg T' hT' => hx g hg T' hT') hr hf hT
  · intro f hf T hT
    obtain ⟨r, hr, hrf⟩ := h𝒱' f hf
    have e : ε (M.act δ x) = fun j => pair ϖ (K δ j) (ε x) := funext fun j => hM.act δ x j
    rw [e, AdicPairingComposition.pair_comp ϖ hT.1 (KernelNullFamily.ker_null hK δ) (ε x)]
    exact AdicPairingComposition.pair_eq_zero_of_smul_mem_span ϖ ev hid (ε x) 𝒱 h𝒱 (fun g hg T' hT' => hx g hg T' hT') hr hrf
      (KernelRowComposition.rows_comp ϖ ev (KernelNullFamily.ker_null hK δ) hR hT)

end PhiModuleTheory.D
end
end
