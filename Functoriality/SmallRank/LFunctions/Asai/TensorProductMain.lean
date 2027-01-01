import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.Assembly.CMFields.Main
import Functoriality.SmallRank.AutomorphicForms.SatakeForm.TemperedParameters
import Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Main
import Functoriality.SmallRank.LFunctions.Asai.RankinSelbergPoleOrder
import Functoriality.SmallRank.LFunctions.Asai.Statement02
import Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Functoriality.SmallRank.LFunctions.Asai.WeilDeligneTensorSquare
import Functoriality.SmallRank.LFunctions.Asai.GlobalIdentity
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Functoriality.SmallRank.LFunctions.Asai.FamilyIntegral
import Functoriality.SmallRank.LFunctions.Asai.SphericalHeckeEigenfunctions
import Functoriality.SmallRank.LFunctions.ExteriorSquare.LittlewoodCombinatorics
import Functoriality.SmallRank.LFunctions.Asai.PoleTheorem
import Functoriality.SmallRank.LFunctions.Asai.OrderCaseAnalysis
import Functoriality.SmallRank.LFunctions.Asai.HeckeCharacterExtension
import Functoriality.SmallRank.LFunctions.Asai.DirichletMeans
import Functoriality.SmallRank.LFunctions.Asai.RamifiedQuadraticBaseChange
import Functoriality.SmallRank.LFunctions.Asai.FirstCoefficientMeans
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SplitMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Functoriality.SmallRank.Assembly.CMFields.Main
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TemperedFormProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr PlaceNorm₂)
theorem tens_card (s t : Multiset ℂ) : Multiset.card (AutomorphicTensorProduct.tens s t) = Multiset.card s * Multiset.card t := by
  simp [AutomorphicTensorProduct.tens, Multiset.card_bind, Multiset.map_const', Multiset.sum_replicate]
theorem tens_sum (s t : Multiset ℂ) : (AutomorphicTensorProduct.tens s t).sum = s.sum * t.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.tens]
  | cons x s ih =>
    have : AutomorphicTensorProduct.tens (x ::ₘ s) t = t.map (x * ·) + AutomorphicTensorProduct.tens s t := by simp [AutomorphicTensorProduct.tens]
    rw [this, Multiset.sum_add, ih, Multiset.sum_map_mul_left]
    simp [add_mul]
theorem norm_sum_unitary_le_card (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.sum‖ ≤ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.sum_cons, Multiset.card_cons]
    have a := norm_add_le x s.sum
    have b := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    have c := h x (Multiset.mem_cons_self _ _)
    push_cast
    linarith
theorem bounded_multiset_map_sum {ι α : Type} (B : Multiset α) (g : α → ι → ℂ) (h : ∀ b ∈ B, Bdd (g b)) :
    Bdd fun v => (B.map fun b => g b v).sum := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, .of_forall fun v => by simp⟩
  | cons x B ih =>
    obtain ⟨C, hC⟩ := h x (Multiset.mem_cons_self _ _)
    obtain ⟨D, hD⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨C + D, (hC.and hD).mono fun v e => ?_⟩
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add e.1 e.2)
theorem count_sum {α : Type} (a : α) (B : Multiset α) :
    ((B.count a : ℕ) : ℂ) = (B.map fun b => ((if a = b then 1 else 0 : ℤ) : ℂ)).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons x B ih =>
    rw [Multiset.count_cons, Multiset.map_cons, Multiset.sum_cons, ← ih]
    by_cases h : a = x
    · subst h; simp [add_comm]
    · simp [h]
section
variable {k : Fld} [NumberField k]
theorem eventually_norm_satake_eq_one_of_mem {C : Multiset (UC k)} (h : Tm C) {a : UC k} (ha : a ∈ C) : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1 :=
  h.mono fun _ hv x hx => hv x (Multiset.mem_bind.2 ⟨a, ha, hx⟩)
theorem hasPlaceMean_satake_sum_mul_conj_for_pairing (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (hp : IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ))) (a b : UC k)
    (ta : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1) (tb : ∀ᶠ v in cofinite, ∀ x ∈ sa b v, ‖x‖ = 1) :
    HasPlaceMean (fun v => (sa a v).sum * conj (sa b v).sum) ((if a = b then 1 else 0 : ℤ) : ℂ) := by
  have ca := ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds a
  have cb := ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds b
  refine (mb _ _ hp).1 _ _ _ ?_ (core lg hp a b (fun v => AutomorphicTensorProduct.tens (sa a v) ((sa b v).map (·⁻¹))) (a.1.1 * b.1.1) ?_)
  · filter_upwards [tb] with v h
    rw [tens_sum]
    congr 1
    rw [map_multiset_sum, Multiset.map_congr rfl fun y hy => Complex.inv_eq_conj (h y hy)]
  · filter_upwards [ta, tb, ca, cb] with v h1 h2 h3 h4
    refine ⟨rfl, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_mul, norm_inv, h1 y hy, h2 w hw]; simp
    · rw [tens_card, Multiset.card_map, h3.1, h4.1]
theorem bdd_pair (a b : UC k) (ta : ∀ᶠ v in cofinite, ∀ x ∈ sa a v, ‖x‖ = 1) (tb : ∀ᶠ v in cofinite, ∀ x ∈ sa b v, ‖x‖ = 1) :
    Bdd fun v => (sa a v).sum * conj (sa b v).sum := by
  refine ⟨(a.1.1 : ℝ) * b.1.1, ?_⟩
  filter_upwards [ta, tb, ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds a, ArtinSatoTate.Wt.sa_card AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds b] with v h1 h2 h3 h4
  rw [norm_mul, Complex.norm_conj]
  have e1 := norm_sum_unitary_le_card _ h1
  have e2 := norm_sum_unitary_le_card _ h2
  rw [h3.1] at e1
  rw [h4.1] at e2
  exact mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
end
end TemperedFormProduct
open TemperedFormProduct
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr PlaceNorm₂)
theorem plK (lg : LogEulerProductOrderEqMean) : PlK := fun k _ => by
  have hp : IsSummableNormSystem (fun v : AutomorphicTensorProduct.Pl k => (SymplecticTransfer.qv v : ℝ)) := by
    refine ⟨fun v => ?_, fun s hs => ?_⟩
    · have : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℕ) := by exact_mod_cast DirichletSeriesPositivity.two_le_norm k v
      simpa [SymplecticTransfer.qv] using this
    · have := (DirichletSeriesPositivity.ideal_summable k hs).comp_injective (i := fun v : AutomorphicTensorProduct.Pl k => v.asIdeal)
        fun a b e => HeightOneSpectrum.ext e
      simpa [SymplecticTransfer.qv, Function.comp_def] using this
  refine ⟨hp, ?_, fun π => ⟨(PolarisedDeformation.mm2.sph_ae' {TotallyRealFunctoriality.ofUnitaryCusp π}).mono fun _ h => h _ (Multiset.mem_singleton_self _), fun v s => ?_⟩⟩
  · have := core lg hp (UC.one k) (UC.one k) (fun _ => {1}) 1 (.of_forall fun v => ⟨by
      rw [ArtinSatoTate.Wt.sa_one AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds]; simp [AutomorphicTensorProduct.tens], by simp, by simp⟩)
    simpa using this
  · obtain ⟨-, -, h1, h2⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds k π.1.1 π.1.2 v
    obtain ⟨α, hα⟩ := h1.1 s
    have e : sa π v = ms α := h2 α hα
    refine ⟨rfl, by rw [e]; simp, fun a ha => ?_⟩
    rw [e] at ha
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨-, z, -, hz⟩ := hα
    rw [hz]
    have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by
      have := AutomorphicTensorProduct.one_lt_q v
      exact Complex.ofReal_ne_zero.2 (by linarith : (0 : ℝ) < SymplecticTransfer.qv v).ne'
    rw [Complex.cpow_def_of_ne_zero q0]
    exact Complex.exp_ne_zero _
theorem ip (lg : LogEulerProductOrderEqMean) (mb : DirichletMeanRules₂) (pk : PlK) : TemperedTraceOrthogonality := fun k _ A B hA hB => by
  obtain ⟨hp, -, -⟩ := pk k
  let m : UC k → UC k → ℂ := fun a b => ((if a = b then 1 else 0 : ℤ) : ℂ)
  let h : UC k → UC k → AutomorphicTensorProduct.Pl k → ℂ := fun a b v => (sa a v).sum * conj (sa b v).sum
  have R := mb _ _ hp
  have step : ∀ a ∈ A, Bdd (fun v => (B.map fun b => h a b v).sum) ∧
      HasPlaceMean (fun v => (B.map fun b => h a b v).sum) (B.map (m a)).sum := fun a ha => by
    have c : ∀ b ∈ B, Bdd (h a b) ∧ HasPlaceMean (h a b) (m a b) := fun b hb =>
      ⟨bdd_pair a b (eventually_norm_satake_eq_one_of_mem hA ha) (eventually_norm_satake_eq_one_of_mem hB hb), hasPlaceMean_satake_sum_mul_conj_for_pairing lg mb hp a b (eventually_norm_satake_eq_one_of_mem hA ha) (eventually_norm_satake_eq_one_of_mem hB hb)⟩
    exact ⟨bounded_multiset_map_sum B (h a) fun b hb => (c b hb).1, R.2.2.2.2.2.2.1 (UC k) B (h a) (m a) c⟩
  have out := R.2.2.2.2.2.2.1 (UC k) A (fun a v => (B.map fun b => h a b v).sum) (fun a => (B.map (m a)).sum) step
  have e1 : (fun v => tr A v * conj (tr B v)) = fun v => (A.map fun a => (B.map fun b => h a b v).sum).sum := funext fun v => by
    have t : ∀ C : Multiset (UC k), tr C v = (C.map fun a => (sa a v).sum).sum := fun C => Multiset.sum_bind _ _
    rw [t, t, map_multiset_sum, Multiset.map_map, ← Multiset.sum_map_mul_right]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => ?_)
    simp only [h, Multiset.sum_map_mul_left]
    simp
  have e2 : ((pr A B : ℕ) : ℂ) = (A.map fun a => (B.map (m a)).sum).sum := by
    rw [pr, Nat.cast_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun a _ => count_sum a B)
  rw [e1, e2]
  exact out
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.A
namespace TensorSquareMultisets
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL
open ArtinSatoTate (sa saI pr)
open TemperedFormProduct (tens_card tens_sum norm_sum_unitary_le_card bounded_multiset_map_sum eventually_norm_satake_eq_one_of_mem)
theorem sum_inv (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : (s.map (·⁻¹)).sum = conj s.sum := by
  have : s.map (·⁻¹) = s.map (conj ·) := Multiset.map_congr rfl fun x hx => Complex.inv_eq_conj (h x hx)
  rw [this, map_multiset_sum]
theorem sq_tens (s t : Multiset ℂ) : ((AutomorphicTensorProduct.tens s t).map (· ^ 2)).sum = (s.map (· ^ 2)).sum * (t.map (· ^ 2)).sum := by
  rw [← tens_sum]
  congr 1
  simp [AutomorphicTensorProduct.tens, Multiset.map_bind, Multiset.bind_map, mul_pow]
theorem sum_sq_eq_of_card_eq_three (s : Multiset ℂ) (hc : Multiset.card s = 3) (h0 : ∀ a ∈ s, a ≠ 0) :
    (s.map (· ^ 2)).sum = s.sum ^ 2 - 2 * (s.map fun a => s.prod * a⁻¹).sum := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hc
  have ha := h0 a (by simp)
  have hb := h0 b (by simp)
  have hc' := h0 c (by simp)
  simp
  field_simp
  ring
theorem norm_prod (s : Multiset ℂ) (h : ∀ x ∈ s, ‖x‖ = 1) : ‖s.prod‖ = 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, norm_mul, h x (Multiset.mem_cons_self _ _), ih fun y hy => h y (Multiset.mem_cons_of_mem hy), one_mul]
theorem tens_unit {s t : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) (ht : ∀ x ∈ t, ‖x‖ = 1) : ∀ x ∈ AutomorphicTensorProduct.tens s t, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hx
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_mul, hs a ha, ht b hb, one_mul]
theorem inv_unit {s : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) : ∀ x ∈ s.map (·⁻¹), ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_inv, hs a ha, inv_one]
theorem bdd_mul {ι : Type} {g h : ι → ℂ} (a : Bdd g) (b : Bdd h) : Bdd fun v => g v * h v := by
  obtain ⟨C, hC⟩ := a
  obtain ⟨D, hD⟩ := b
  refine ⟨C * D, (hC.and hD).mono fun v e => ?_⟩
  rw [norm_mul]
  exact mul_le_mul e.1 e.2 (norm_nonneg _) ((norm_nonneg _).trans e.1)
theorem bdd_conj {ι : Type} {g : ι → ℂ} (a : Bdd g) : Bdd fun v => conj (g v) := by
  obtain ⟨C, hC⟩ := a
  exact ⟨C, hC.mono fun v e => by rwa [Complex.norm_conj]⟩
theorem bdd_c {ι : Type} (c : ℂ) {g : ι → ℂ} (a : Bdd g) : Bdd fun v => c * g v :=
  bdd_mul ⟨‖c‖, .of_forall fun _ => le_rfl⟩ a
theorem bdd_add {ι : Type} {g h : ι → ℂ} (a : Bdd g) (b : Bdd h) : Bdd fun v => g v + h v := by
  obtain ⟨C, hC⟩ := a
  obtain ⟨D, hD⟩ := b
  exact ⟨C + D, (hC.and hD).mono fun v e => (norm_add_le _ _).trans (add_le_add e.1 e.2)⟩
section
variable {k : Fld} [NumberField k]
theorem isobaricSatake_singleton₅ (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) : saI {ρ} v = sa ρ v := by simp [saI]
theorem tr_one (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) : tr {ρ} v = (sa ρ v).sum := by rw [tr, isobaricSatake_singleton₅]
theorem tempered_singleton_iff₂ (ρ : UC k) : Tm {ρ} ↔ ∀ᶠ v in cofinite, ∀ a ∈ sa ρ v, ‖a‖ = 1 := by simp only [Tm, isobaricSatake_singleton₅]
theorem eventually_spherical_cofinite (pk : PlK) (A : Multiset (UC k)) : ∀ᶠ v in cofinite, AllSphericalAt A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π h => by simp at h
  | cons x A ih =>
    filter_upwards [ih, ((pk k).2.2 x).1] with v a b π h
    rcases Multiset.mem_cons.1 h with rfl | h
    · exact b
    · exact a π h
theorem bdd_f (pk : PlK) (ρ : UC k) (hρ : ∀ᶠ v in cofinite, ∀ a ∈ sa ρ v, ‖a‖ = 1) (f : ℂ → ℂ) (hf : ∀ x, ‖x‖ = 1 → ‖f x‖ = 1) :
    Bdd fun v => ((sa ρ v).map f).sum := by
  refine ⟨ρ.1.1, ?_⟩
  filter_upwards [hρ, ((pk k).2.2 ρ).1] with v a b
  have e := norm_sum_unitary_le_card ((sa ρ v).map f) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact hf y (a y hy)
  rwa [Multiset.card_map, (((pk k).2.2 ρ).2 v b).2.1] at e
theorem tr_bind (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : tr A v = (A.map fun ρ => (sa ρ v).sum).sum := Multiset.sum_bind _ _
theorem p2_bind (A : Multiset (UC k)) (v : AutomorphicTensorProduct.Pl k) : p2 A v = (A.map fun ρ => p2 {ρ} v).sum := by
  simp only [p2, saI, Multiset.map_bind, Multiset.sum_bind]
  simp
theorem bdd_tr (pk : PlK) (A : Multiset (UC k)) (hA : Tm A) : Bdd (tr A) := by
  have : tr A = fun v => (A.map fun ρ => (sa ρ v).sum).sum := funext (tr_bind A)
  rw [this]
  refine bounded_multiset_map_sum A (fun ρ v => (sa ρ v).sum) fun ρ hρ => ?_
  simpa using bdd_f pk ρ (eventually_norm_satake_eq_one_of_mem hA hρ) id fun x h => h
theorem bounded_trace_mul_conj_trace (pk : PlK) {A B : Multiset (UC k)} (hA : Tm A) (hB : Tm B) : Bdd fun v => tr A v * conj (tr B v) :=
  bdd_mul (bdd_tr pk A hA) (bdd_conj (bdd_tr pk B hB))
theorem inner_multiplicity_congr_of_trace_eq (ip : TemperedTraceOrthogonality) (mb : DirichletMeanRules₂) (pk : PlK) {A B C D : Multiset (UC k)} (hA : Tm A) (hB : Tm B) (hC : Tm C) (hD : Tm D)
    (h : ∀ᶠ v in cofinite, tr A v * conj (tr B v) = tr C v * conj (tr D v)) : pr A B = pr C D := by
  have R := mb _ _ (pk k).1
  have := R.2.2.2.2.1 _ _ _ (R.1 _ _ _ h (ip k A B hA hB)) (ip k C D hC hD)
  exact_mod_cast this
theorem sq_mean (ip : TemperedTraceOrthogonality) (mb : DirichletMeanRules₂) (pk : PlK) {A B : Multiset (UC k)} (hA : Tm A) (hB : Tm B) :
    HasPlaceMean (fun v => (tr A v - 2 * tr B v) * conj (tr A v - 2 * tr B v)) ((pr A A : ℂ) + -2 * pr A B + (-2 * pr B A + 4 * pr B B)) := by
  have R := mb _ _ (pk k).1
  have a := bounded_trace_mul_conj_trace pk hA hA
  have b := bdd_c (-2) (bounded_trace_mul_conj_trace pk hA hB)
  have c := bdd_c (-2) (bounded_trace_mul_conj_trace pk hB hA)
  have d := bdd_c 4 (bounded_trace_mul_conj_trace pk hB hB)
  have m := R.2.1 _ _ _ _ (bdd_add a b) (bdd_add c d)
    (R.2.1 _ _ _ _ a b (ip k A A hA hA) (R.2.2.1 _ _ (-2) (ip k A B hA hB)))
    (R.2.1 _ _ _ _ c d (R.2.2.1 _ _ (-2) (ip k B A hB hA)) (R.2.2.1 _ _ 4 (ip k B B hB hB)))
  refine R.1 _ _ _ (.of_forall fun v => ?_) m
  simp only [map_sub, map_mul, Complex.conj_ofNat]
  ring
end
theorem card_le_pr' {k : Fld} [NumberField k] (Z : Multiset (UC k)) : Multiset.card Z ≤ pr Z Z := by
  have := Multiset.card_nsmul_le_sum (s := Z.map fun B => Z.count B) (a := 1) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact Multiset.one_le_count_iff_mem.2 hy
  simpa [pr] using this
theorem pr_singleton_left {k : Fld} [NumberField k] (Y : UC k) (X : Multiset (UC k)) : pr {Y} X = X.count Y := by simp [pr]
theorem pr_singleton_right {k : Fld} [NumberField k] (Y : UC k) (X : Multiset (UC k)) : pr X {Y} = X.count Y := by
  induction X using Multiset.induction_on with
  | empty => simp [pr]
  | cons x X ih =>
    simp only [pr, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    rw [ih, Multiset.count_cons, Multiset.count_singleton]
    by_cases h : x = Y
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]
theorem r_unit {s : Multiset ℂ} (hs : ∀ x ∈ s, ‖x‖ = 1) : ∀ x ∈ s.map (fun a => s.prod * a⁻¹), ‖x‖ = 1 := by
  intro x hx
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
  rw [norm_mul, norm_inv, hs a ha, norm_prod s hs, inv_one, one_mul]
section
variable {k : Fld} [NumberField k]
theorem tempered_of_satake_inv (pk : PlK) (π π' : UC k) (s' : ∀ v, (RamanujanSelberg.sph π' v ↔ RamanujanSelberg.sph π v) ∧ (RamanujanSelberg.sph π v → sa π' v = (sa π v).map (·⁻¹)))
    (hT : Tm {π}) : Tm {π'} := by
  rw [tempered_singleton_iff₂] at hT ⊢
  filter_upwards [hT, ((pk k).2.2 π).1] with v a b
  rw [(s' v).2 b]
  exact inv_unit a
end
end TensorSquareMultisets
end CyclicBaseChange.A
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical Kronecker
noncomputable section
namespace CyclicBaseChange.A
namespace SymmSquareLocalExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open ArtinSatoTate (sa saI)
theorem centralCharacter_eq_det_three (S : SupercuspidalCorrespondenceExists) (x : Pt) (π : Cusp x.k (Fin 3)) {ω : Hecke x.k} (h : π.IsCC ω) (σ : x.W →* Mat 3 ℂ) (s : Smooth σ)
    (e : ch σ = chP x (π.par x)) (t) (w : x.W) : Z x (ω.cusp.par x) t w = (σ w).det := by
  have L := LocalCoefficients.locF_holds _ 3 π x.v
  rw [TotallyRealFunctoriality.CentralCharacterParameters.char_par' S x ω, Z_parQ LocalCoefficients.wlf x ((LocalCoefficients.habs _).2 ω |>.2 x.v).1]
  exact (((LocalCoefficients.recs S).1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) s e w).symm
end SymmSquareLocalExactness
open SymmSquareLocalExactness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open ArtinSatoTate (sa saI)
end CyclicBaseChange.A
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem realParameter_twist_abs_imaginary (π : Cusp k (Fin n)) (t : ℝ) (w : RP k) :
    (π.twAbs (t * Complex.I)).parR w = tenP (l := locR) (π.parR w) {(.inl (false, t), 0)} := by
  rw [Cusp.twAbs_eq, ((LocalCoefficients.locInf k n π).1 w).2.2.2.1 _ false t 0 fun y => ?_]
  show ((abI _ : ℝ) : ℂ) ^ (t * Complex.I : ℂ) = _
  simp [abI, adelicDet, jR, chR, Pi.mulSingle_apply, apply_ite, Finset.prod_ite_eq']
theorem resRC_tensor_imaginary_twist (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) (t : ℝ) :
    restrictRealParameterToComplex (tenP (l := locR) φ {(.inl (false, t), 0)}) = (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + t * Complex.I) := by
  have h : ∀ a : SymmetricPowerDeduction.RI × ℝ, restrictRealParameterToComplex ((locR.ten a.1 (.inl (false, t))).map fun c => (c, a.2 + 0)) =
      (restrictRealParameterToComplex {a}).map fun a => (a.1, a.2 + t * Complex.I) := by
    rintro ⟨a | a, x⟩ <;> simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, restrictRealParameterToComplex] <;> ring_nf <;> simp
  show restrictRealParameterToComplex (φ.bind fun a => ({(.inl (false, t), 0)} : Multiset (SymmetricPowerDeduction.RI × ℝ)).bind fun b =>
    (locR.ten a.1 b.1).map fun c => (c, a.2 + b.2)) = _
  simp only [Multiset.singleton_bind]
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex]
  | cons a φ ih =>
    have e1 : ∀ (x y : Multiset (SymmetricPowerDeduction.RI × ℝ)), restrictRealParameterToComplex (x + y) = restrictRealParameterToComplex x + restrictRealParameterToComplex y := fun x y => by simp [restrictRealParameterToComplex]
    have e2 : a ::ₘ φ = {a} + φ := rfl
    rw [Multiset.cons_bind, e1, ih, e2, e1, Multiset.map_add, ← h a]
theorem infChar_twist_abs_imaginary (π : Cusp k (Fin n)) (t : ℝ) (τ : k →+* ℂ) :
    (π.twAbs (t * Complex.I)).inf τ = (π.inf τ).map (· + t * Complex.I) := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [realParameter_twist_abs_imaginary, resRC_tensor_imaginary_twist]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [pz, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
  · rw [CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf]
    simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    exact Multiset.map_congr rfl fun a _ => by ring
theorem card_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset.card (restrictRealParameterToComplex φ) = Multiset.card (ArtinSatoTate.wtP φ) := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, ArtinSatoTate.wtP]
  | cons a φ ih =>
    obtain ⟨a | a, x⟩ := a <;> simp_all [restrictRealParameterToComplex, ArtinSatoTate.wtP]
theorem card_inf (π : UC k) (τ : k →+* ℂ) : Multiset.card (π.1.2.inf τ) = π.1.1 := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [pz, Multiset.card_map, card_res]; exact ArtinSatoTate.Wt.card_par π _
  · rw [pz, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  · rw [antiholomorphicExponents, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
end CyclicBaseChange.L.UnitaryCuspFormChoice
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.L.UnitaryCuspFormChoice
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open CyclicBaseChange.A CyclicBaseChange.A.TensorSquareMultisets
open ArtinSatoTate (sa saI pr)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem nS (S : Finset (AutomorphicTensorProduct.Pl k)) : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.eventually_cofinite_notMem
end CyclicBaseChange.L.UnitaryCuspFormChoice
end
end
namespace CyclicBaseChange.A
theorem flickerIntegralPole_holds : FlickerIntegralPole := asP (globP dominatedFamilyContinuation_holds) (dist hkE)
theorem plK' : PlK := plK logEulerProductOrderEqMean_holds
theorem ip' : TemperedTraceOrthogonality := ip logEulerProductOrderEqMean_holds meanB plK'
variable (O : TotallyRealFunctoriality.Open)
include O
end CyclicBaseChange.A
