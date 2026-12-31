import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.Uniqueness
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.PositiveDegreeCharacters
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.AsaiRepresentation

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Kronecker
open QuaternionForms (WeilGroup)

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.SpinorDefinitions (kv)
namespace Locality
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ}

abbrev bar (f : Form K) : Form K := ⟨f.n, f.pos, fun g => conj (f.φ g), Proofs₂.ConjugateCuspForms.cusp_conj _ f.cusp⟩
theorem bar_eigen {f : Form K} (h : Eigen f) : Eigen (bar f) := h.mono fun v ⟨a, h⟩ => ⟨_, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩
theorem bar_cl {f : Form K} (h : Eigen f) {φ} (c : InCuspidalClass f φ) : InCuspidalClass (bar f) fun g => conj (φ g) :=
  s_IwahoriForms_St_clB K _ _ _ _ _ _ φ (h.mono fun v ⟨a, h⟩ => ⟨a, h, Proofs₂.ConjugateCuspForms.sat_conj v _ a h⟩) c

def kron (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin (n * m)) (Fin (n * m)) ℂ := (A ⊗ₖ B.map conj).submatrix finProdFinEquiv.symm finProdFinEquiv.symm
theorem kron_mul (A A' : Matrix (Fin n) (Fin n) ℂ) (B B' : Matrix (Fin m) (Fin m) ℂ) : kron (A * A') (B * B') = kron A B * kron A' B' := by
  rw [kron, kron, kron, submatrix_mul_equiv, Matrix.map_mul, mul_kronecker_mul]
theorem kron_trace (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ) : (kron A B).trace = A.trace * conj B.trace := by
  have : (kron A B).trace = (A ⊗ₖ B.map conj).trace := Equiv.sum_comp finProdFinEquiv.symm fun x => (A ⊗ₖ B.map conj) x x
  rw [this, trace_kronecker]; simp [trace]
def kronParam {s : ℕ} (d : Fin s → ℕ) (a b : Fin s) : Param (UnitaryGroupProduct d) (d a * d b) where
  toFun U := ⟨kron (U a).val (U b).val, by
    rw [mem_unitaryGroup_iff', show star (kron (U a).val (U b).val) = kron (star (U a).val) (star (U b).val) by ext; simp [kron], ← kron_mul, (U a).2.1, (U b).2.1]; simp [kron]⟩
  map_one' := Subtype.ext (by simp [kron])
  map_mul' U U' := Subtype.ext (by simp [kron_mul])
  continuous_toFun := Continuous.subtype_mk (continuous_matrix fun _ _ => ((continuous_subtype_val.comp (continuous_apply a)).matrix_elem _ _).mul
    (continuous_conj.comp ((continuous_subtype_val.comp (continuous_apply b)).matrix_elem _ _))) _

theorem one_mem : (1 : ℂ → ℂ) ∈ laurent v := Submodule.subset_span ⟨0, funext fun _ => zpow_zero _⟩
variable [AdeleTopologyProperties K]
theorem roots_le {μ ψ ϖ} {le : m ≤ n} {𝒟 : Set (Datum v n m)} {β β' ε ε'} (h : HasFactors μ ψ ϖ le 𝒟 β ε) (h' : HasFactors μ ψ ϖ le 𝒟 β' ε') (h0 : 0 ∉ β) : β ≤ β' := by
  have La := s_laurent K v
  have : ∀ F ∈ laurent v, ∃ F' ∈ laurent v, ∀ s, eulerFactorPolynomial β' (qs v s) * F s = F' s * eulerFactorPolynomial β (qs v s) := fun F hF => by
    rw [← h.left] at hF
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨d, hd, r⟩ := hF
      obtain ⟨F', -, r', -⟩ := h'.equation d hd
      exact ⟨F', r'.1, congrFun (La.same 0 _ (La.mul _ (La.euler β').1 _ r.1) _ (La.mul _ r'.1 _ (La.euler β).1) fun s hs => by
        simp only [Pi.mul_apply, r.2.2 s hs, r'.2.2 s hs]; ring)⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add F G _ _ a b =>
      obtain ⟨F', a, a'⟩ := a
      obtain ⟨G', b, b'⟩ := b
      exact ⟨_, add_mem a b, fun s => by simp [mul_add, add_mul, a', b']⟩
    | smul c F _ a =>
      obtain ⟨F', a, a'⟩ := a
      exact ⟨_, Submodule.smul_mem _ c a, fun s => by simp [mul_left_comm, mul_assoc, a']⟩
  obtain ⟨F, m, e⟩ := this 1 one_mem
  exact La.dvd β β' h0 F m (by simpa using e)

theorem factors (H : Factors K) (L : Place v) (hL : IsStandard L.μ L.ψ) {f f' : Form K} (le : f'.n ≤ f.n) {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ (GLv v f.n) V} {π' : Representation ℂ (GLv v f'.n) V'} {i i'} (c : IsComponent f π i) (c' : IsComponent f' π' i') :
    ∃ ε, HasFactors L.μ L.ψ L.ϖ le (rankinSelbergData (whittakerModel π L.ψ) (whittakerModel π' L.ψ⁻¹)) (lr (product f f') v) ε := by
  obtain ⟨⟨Y, hY⟩, H⟩ := H f f' le (s_model K _ v _ _ _ c).1 (s_model K _ v _ _ _ c').1
  obtain ⟨D, hD⟩ := adelic_analysis_aux_one K
  obtain ⟨e, -, H⟩ := H Y D v _ _ _ V V' π π' i i' hY hD hL L.unif c c'
  exact ⟨_, H⟩

omit [AdeleTopologyProperties K] in
theorem eq_of_means {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [T2Space X] [CompactSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {S : Set X} (hS : IsClopen S) {F F' : X → ℂ} (c : ContinuousOn F S) (c' : ContinuousOn F' S) (h : ⨍ x in S, F x * conj (F x) ∂μ = ⨍ x in S, F' x * conj (F x) ∂μ)
    (h' : ⨍ x in S, F x * conj (F' x) ∂μ = ⨍ x in S, F' x * conj (F' x) ∂μ) {x} (hx : x ∈ S) : F x = F' x := by
  have i : ∀ {A B : X → ℂ}, ContinuousOn A S → ContinuousOn B S → IntegrableOn (fun x => A x * conj (B x)) S μ := fun a b =>
    (a.mul (continuous_conj.comp_continuousOn b)).integrableOn_compact hS.1.isCompact
  have p : (μ.real S)⁻¹ ≠ 0 := inv_ne_zero (ENNReal.toReal_ne_zero.2 ⟨hS.2.measure_ne_zero μ ⟨x, hx⟩, measure_ne_top _ _⟩)
  rw [setAverage_eq, setAverage_eq, smul_right_inj p] at h h'
  have cn : ContinuousOn (fun x => normSq (F x - F' x)) S := continuous_normSq.comp_continuousOn (c.sub c')
  have z : ∫ x in S, normSq (F x - F' x) ∂μ = 0 := by
    rw [← ofReal_eq_zero, ← integral_complex_ofReal]
    simp only [← mul_conj, map_sub, mul_sub, sub_mul]
    refine (integral_sub ((i c c).sub (i c' c)) ((i c c').sub (i c' c'))).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub (i c c) (i c' c), integral_sub (i c c') (i c' c'), h, h']; simp
  rw [integral_eq_zero_iff_of_nonneg (fun x => normSq_nonneg _) (cn.integrableOn_compact hS.1.isCompact)] at z
  simpa [sub_eq_zero] using Measure.eqOn_open_of_ae_eq z hS.2 cn continuousOn_const hx
end Locality
open Locality Local.Uniq

end GeneralLinearForms.Pairs
