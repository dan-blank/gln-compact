import Reciprocity.RegularWeight.HomologicalAlgebra.EquivariantCochains.Defs
import Functoriality.SmallRank.Topology.AlexanderSpanier.StarShapedExhaustion
import Functoriality.SmallRank.Topology.CompactSupportCohomology.Vanishing
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.QuotientCoinvariants
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.ClosureProperties
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.MayerVietorisStep
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.FiniteKernels
import Reciprocity.RegularWeight.HomologicalAlgebra.CompactSupports.DirectedQuasiIsomorphisms
import Reciprocity.RegularWeight.HomologicalAlgebra.Annihilators.TorsionCoefficients
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.UniversalCoefficients
import Reciprocity.RegularWeight.Statements.ArithmeticCohomology.FormalProperties
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CochainAnnihilation
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.LevelChangeMap
import Reciprocity.RegularWeight.HomologicalAlgebra.IntegralDuality.CupProductLeibniz
section
open Topology Filter
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc StarHull)
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
noncomputable section
namespace IntegralDuality.SquareZeroAcyclicity
def opMod (N : Type) [AddCommGroup N] : Module ℤᵐᵒᵖ N := Module.compHom N (RingEquiv.toOpposite ℤ).symm.toRingHom
attribute [local instance] opMod
theorem opCen (N : Type) [AddCommGroup N] : IsCentralScalar ℤ N := ⟨fun _ _ => rfl⟩
attribute [local instance] opCen
abbrev SqRing (N : Type) [AddCommGroup N] : Type := TrivSqZeroExt ℤ N
instance sqRing (N : Type) [AddCommGroup N] : CommRing (SqRing N) := TrivSqZeroExt.commRing

variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] {q : ℕ}

def incl (f : AlexanderSpanierCochain₂ S D N q) : AlexanderSpanierCochain₂ S D (SqRing N) q := fun σ x => TrivSqZeroExt.inr (f σ x)
def proj (g : AlexanderSpanierCochain₂ S D (SqRing N) q) : AlexanderSpanierCochain₂ S D N q := fun σ x => (g σ x).snd

theorem sgn_ring (i : ℕ) (y : SqRing N) : (-1 : SqRing N) ^ i * y = ((-1 : ℤ) ^ i) • y := by
  rw [show ((-1 : SqRing N) ^ i) = (((-1 : ℤ) ^ i : ℤ) : SqRing N) by push_cast; rfl, ← zsmul_eq_mul]

theorem sgn_mod (i : ℕ) (n : N) : (-1 : Λ) ^ i • n = ((-1 : ℤ) ^ i) • n := by
  rw [show ((-1 : Λ) ^ i) = (((-1 : ℤ) ^ i : ℤ) : Λ) by push_cast; rfl, Int.cast_smul_eq_zsmul]

theorem sqRing_snd_zsmul (z : ℤ) (y : SqRing N) : (z • y).snd = z • y.snd := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k _ => simp [add_smul]
  | pred k _ => simp [sub_smul]

theorem sqRing_fst_zsmul (z : ℤ) (y : SqRing N) : (z • y).fst = z • y.fst := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k _ => simp [add_smul]; ring
  | pred k _ => simp [sub_smul]; ring

theorem proj_dif (g : AlexanderSpanierCochain₂ S D (SqRing N) q) : proj (ArithmeticGroupCohomology.Top.dif q g) = IntegralDuality.Top.dif Λ q (proj g) := by
  funext σ x
  simp only [proj, ArithmeticGroupCohomology.Top.dif, IntegralDuality.Top.dif, LinearMap.coe_mk, AddHom.coe_mk]
  rw [TrivSqZeroExt.snd_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sgn_mod (Λ := Λ), sgn_ring, sqRing_snd_zsmul]

theorem proj_incl (f : AlexanderSpanierCochain₂ S D N q) : proj (incl f) = f := rfl

theorem incl_inj {f f' : AlexanderSpanierCochain₂ S D N q} (h : incl f = incl f') : f = f' := by
  rw [← proj_incl f, h, proj_incl]

theorem dif_incl (f : AlexanderSpanierCochain₂ S D N q) : ArithmeticGroupCohomology.Top.dif q (incl f) = incl (IntegralDuality.Top.dif Λ q f) := by
  funext σ x
  refine TrivSqZeroExt.ext ?_ ?_
  · simp only [incl, ArithmeticGroupCohomology.Top.dif, LinearMap.coe_mk, AddHom.coe_mk]
    rw [TrivSqZeroExt.fst_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sgn_ring, sqRing_fst_zsmul]
    simp
  · exact congrFun (congrFun (proj_dif (Λ := Λ) (incl f)) σ) x

theorem incl_zero : incl (0 : AlexanderSpanierCochain₂ S D N q) = 0 := by
  funext σ x; simp [incl]

variable [TopologicalSpace D]

theorem van_incl {U : Set (S × D)} {f : AlexanderSpanierCochain₂ S D N q} (h : f ∈ IntegralDuality.Top.van Λ N U q) :
    incl f ∈ ArithmeticGroupCohomology.Top.van (SqRing N) U q := fun p hp =>
  (h p hp).mono fun x hx => by simp [incl, hx]

theorem van_proj {U : Set (S × D)} {g : AlexanderSpanierCochain₂ S D (SqRing N) q} (h : g ∈ ArithmeticGroupCohomology.Top.van (SqRing N) U q) :
    proj g ∈ IntegralDuality.Top.van Λ N U q := fun p hp =>
  (h p hp).mono fun x hx => by simp [proj, hx]

theorem vanishing_antitone {U V : Set (S × D)} (h : U ⊆ V) : IntegralDuality.Top.van Λ N V q ≤ IntegralDuality.Top.van Λ N U q :=
  fun _ hf p hp => hf p (h hp)

theorem lift {P : IntegralDuality.Top.Fam Λ S D N} {Q : ArithmeticGroupCohomology.Top.Fam S D (SqRing N)}
    (hPQ : ∀ q f, f ∈ P q → incl f ∈ Q q) (hQP : ∀ q g, g ∈ Q q → proj g ∈ P q) {f : AlexanderSpanierCochain₂ S D N q}
    (hf : f ∈ IntegralDuality.Top.cyc P q) (hE : incl f ∈ ArithmeticGroupCohomology.Top.cyc Q q → incl f ∈ ArithmeticGroupCohomology.Top.coboundaryFamily₂ Q q) : f ∈ IntegralDuality.Top.coboundaryFamily P q := by
  obtain ⟨hP, hk⟩ := hf
  have hk' : IntegralDuality.Top.dif Λ q f = 0 := LinearMap.mem_ker.1 hk
  have h := hE ⟨hPQ q f hP, LinearMap.mem_ker.2 (by rw [dif_incl (Λ := Λ), hk', incl_zero])⟩
  cases q with
  | zero =>
    have h0 : incl f = incl (0 : AlexanderSpanierCochain₂ S D N 0) := by rw [incl_zero]; exact (Submodule.mem_bot _).1 h
    rw [incl_inj h0]; exact zero_mem _
  | succ m =>
    obtain ⟨g, hg, hdg⟩ := Submodule.mem_map.1 h
    refine Submodule.mem_map.2 ⟨proj g, hQP m g hg, ?_⟩
    rw [← proj_dif (Λ := Λ), hdg, proj_incl]

theorem mem_sup {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Set (S × D)}
    (P : Set (S × D) → Submodule R M) (hP : ∀ C C', C ⊆ C' → P C ≤ P C') {x : M} :
    x ∈ (⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, P C) ↔ ∃ C, (Cpc C ∧ C ⊆ U) ∧ x ∈ P C := by
  constructor
  · intro hx
    exact ModularityOverCMFields.CompactSupportGluing.mem_bsup (Λ := R) {C : Set (S × D) | Cpc C ∧ C ⊆ U} P
      ⟨∅, ModularityOverCMFields.CompactSupportGluing.compactSupportSet_empty, Set.empty_subset _⟩ (fun a ha b hb =>
        ⟨a ∪ b, ⟨ModularityOverCMFields.CompactSupportGluing.compactSupportSet_union ha.1 hb.1, Set.union_subset ha.2 hb.2⟩,
          hP _ _ Set.subset_union_left, hP _ _ Set.subset_union_right⟩) hx
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun C (_ : C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}) => P C) C hC le_rfl) h

theorem acyc' : IntegralDuality.Top.Acyc := by
  intro S D Λ N _ _ _ _ _ _ _ U hU hne hst q f hf
  exact lift (Q := ArithmeticGroupCohomology.Top.van (SqRing N) U) (fun _ _ h => van_incl h) (fun _ _ h => van_proj h) hf
    fun h => ArithmeticGroupCohomology.Top.acyc S D (SqRing N) U hU hne hst q h

theorem hcTop' : IntegralDuality.Top.HcTop := by
  intro S D Λ N _ _ _ _ n hn U hU q hq c hc
  refine lift (P := IntegralDuality.Top.cpU Λ N U)
    (Q := fun q => ⨆ C ∈ {C : Set (S × D) | Cpc C ∧ C ⊆ U}, ArithmeticGroupCohomology.Top.van (SqRing N) Cᶜ q) ?_ ?_ hc
    fun h => ArithmeticGroupCohomology.Top.hcTop ArithmeticGroupCohomology.Top.box ArithmeticGroupCohomology.Top.acyc S D (SqRing N) n hn U hU q hq h
  · intro m f hf
    obtain ⟨C, hC, hv⟩ := (mem_sup (fun C => IntegralDuality.Top.van Λ N Cᶜ m)
      (fun _ _ h => vanishing_antitone (Set.compl_subset_compl.2 h))).1 hf
    exact (mem_sup _ (fun _ _ h => ModularityOverCMFields.CompactSupportGluing.van_anti (Set.compl_subset_compl.2 h) m)).2 ⟨C, hC, van_incl hv⟩
  · intro m g hg
    obtain ⟨C, hC, hv⟩ := (mem_sup _ (fun _ _ h => ModularityOverCMFields.CompactSupportGluing.van_anti (Set.compl_subset_compl.2 h) m)).1 hg
    exact (mem_sup (fun C => IntegralDuality.Top.van Λ N Cᶜ m)
      (fun _ _ h => vanishing_antitone (Set.compl_subset_compl.2 h))).2 ⟨C, hC, van_proj hv⟩

end IntegralDuality.SquareZeroAcyclicity
end
end
section
open Topology Filter IntegralDuality.Top
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc StarHull)
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FibreIntegration
variable {S D Λ N : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] {q : ℕ}

theorem mem_bsup {M ι : Type} [AddCommGroup M] [Module Λ M] (A : Set ι) (P : ι → Submodule Λ M)
    (hne : A.Nonempty) (hd : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, P a ≤ P c ∧ P b ≤ P c) {x : M}
    (hx : x ∈ ⨆ a ∈ A, P a) : ∃ a ∈ A, x ∈ P a := by
  rw [iSup_subtype'] at hx
  have : Nonempty A := hne.to_subtype
  obtain ⟨a, ha⟩ := (Submodule.mem_iSup_of_directed _ (by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨c, hc, h1, h2⟩ := hd a ha b hb
    exact ⟨⟨c, hc⟩, h1, h2⟩)).1 hx
  exact ⟨a, a.2, ha⟩

theorem van_anti {U V : Set (S × D)} (h : U ⊆ V) (q : ℕ) : van Λ N V q ≤ van Λ N U q :=
  fun _ hf p hp => hf p (h hp)

theorem compactSupportCondition_empty : Cpc (∅ : Set (S × D)) := ⟨by simp, fun _ => by simp⟩

theorem compactSupportCondition_union {C C' : Set (S × D)} (h : Cpc C) (h' : Cpc C') : Cpc (C ∪ C') :=
  ⟨by rw [Set.image_union]; exact h.1.union h'.1, fun σ => (h.2 σ).union (h'.2 σ)⟩

theorem mem_compactSupport_iff {c : AlexanderSpanierCochain₂ S D N q} : c ∈ compactSupportCochains₃ S D Λ N q ↔ ∃ C : Set (S × D), Cpc C ∧ c ∈ van Λ N Cᶜ q := by
  constructor
  · intro hc
    exact mem_bsup {C : Set (S × D) | Cpc C} (fun C => van Λ N Cᶜ q) ⟨∅, compactSupportCondition_empty⟩
      (fun a ha b hb => ⟨a ∪ b, compactSupportCondition_union ha hb,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_left) q,
        van_anti (Set.compl_subset_compl.2 Set.subset_union_right) q⟩) hc
  · rintro ⟨C, hC, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set (S × D)) (_ : C ∈ {C : Set (S × D) | Cpc C}) => van Λ N Cᶜ q)
      C hC le_rfl) h

theorem vanishing_compl_mono {K K' : Set D} (h : K' ⊆ K) (q : ℕ) : cellVanishingCochains Λ N K'ᶜ q ≤ cellVanishingCochains Λ N Kᶜ q :=
  fun _ hf p hp => hf p fun hm => hp (h hm)

theorem mem_compact_univ_iff {c : AlexanderSpanierCochain₂ Unit D N q} :
    c ∈ cellCompactCochains Λ N (Set.univ : Set D) q ↔ ∃ K : Set D, IsCompact K ∧ c ∈ cellVanishingCochains Λ N Kᶜ q := by
  constructor
  · intro hc
    obtain ⟨K, hK, h⟩ := mem_bsup {C : Set D | IsCompact C ∧ C ⊆ Set.univ} (fun C => cellVanishingCochains Λ N Cᶜ q)
      ⟨∅, isCompact_empty, Set.empty_subset _⟩
      (fun a ha b hb => ⟨a ∪ b, ⟨ha.1.union hb.1, Set.subset_univ _⟩,
        vanishing_compl_mono Set.subset_union_left q, vanishing_compl_mono Set.subset_union_right q⟩) hc
    exact ⟨K, hK.1, h⟩
  · rintro ⟨K, hK, h⟩
    exact (le_iSup₂_of_le (f := fun (C : Set D) (_ : C ∈ {C : Set D | IsCompact C ∧ C ⊆ Set.univ}) =>
      cellVanishingCochains Λ N Cᶜ q) K ⟨hK, Set.subset_univ _⟩ le_rfl) h

def fibre (c : AlexanderSpanierCochain₂ S D N q) (σ : S) : AlexanderSpanierCochain₂ Unit D N q := fun _ => c σ

theorem fibre_cpt {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) (σ : S) : fibre c σ ∈ cellCompactCochains Λ N (Set.univ : Set D) q := by
  obtain ⟨C, hC, h⟩ := mem_compactSupport_iff.1 hc
  exact mem_compact_univ_iff.2 ⟨{x | (σ, x) ∈ C}, hC.2 σ, fun p hp => h (σ, p.2) hp⟩

theorem fibre_ker {c : AlexanderSpanierCochain₂ S D N q} (hc : dif Λ q c = 0) (σ : S) : dif Λ q (fibre c σ) = 0 := by
  funext _ x
  exact congrFun (congrFun hc σ) x

theorem fibre_cyc {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) q) (σ : S) :
    fibre c σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) q :=
  ⟨fibre_cpt hc.1 σ, LinearMap.mem_ker.2 (fibre_ker (LinearMap.mem_ker.1 hc.2) σ)⟩

theorem fibre_van {c : AlexanderSpanierCochain₂ S D N q} {C : Set (S × D)} (h : c ∈ van Λ N Cᶜ q) {σ : S} (hσ : σ ∉ Prod.fst '' C) :
    fibre c σ ∈ cellVanishingCochains Λ N (Set.univ : Set D) q :=
  fun p _ => h (σ, p.2) fun hm => hσ ⟨_, hm, rfl⟩

theorem dif_congr {S' : Type} {c : AlexanderSpanierCochain₂ S D N q} {c' : AlexanderSpanierCochain₂ S' D N q} {σ : S} {σ' : S'} (h : c σ = c' σ') :
    dif Λ q c σ = dif Λ q c' σ' := by
  funext x
  simp [dif, h]

theorem exact_vanishing_univ (hA : Acyc) {n : ℕ} (e : D ≃ₜ (Fin n → ℝ)) :
    IsExactFamily (van Λ N (Set.univ : Set (S × D))) := by
  have : T2Space D := e.isEmbedding.t2Space
  have : LocallyCompactSpace D := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology D := e.isEmbedding.secondCountableTopology
  refine hA S D Λ N Set.univ (fun _ => by simp) (fun _ => ⟨e.symm 0, trivial⟩) fun σ C hC _ => ?_
  obtain ⟨R, hR, hs⟩ := (hC.image e.continuous).isBounded.subset_closedBall_lt 0 (0 : Fin n → ℝ)
  have him : e '' (e ⁻¹' Metric.closedBall 0 R) = Metric.closedBall 0 R :=
    Set.image_preimage_eq _ e.surjective
  refine ⟨e ⁻¹' Metric.closedBall 0 R, ?_, fun x hx => hs ⟨x, hx, rfl⟩, fun _ _ => trivial, n, e,
    e.isEmbedding, e.symm 0, ?_, fun y hy => ?_⟩
  · rw [← e.image_symm]
    exact (isCompact_closedBall 0 R).image e.symm.continuous
  · simp [hR.le]
  · rw [him]
    exact (convex_closedBall 0 R).segment_subset (by simp [hR.le]) hy

theorem glue (hE : IsExactFamily (van Λ N (Set.univ : Set (S × D)))) {c : AlexanderSpanierCochain₂ S D N q}
    (hc : c ∈ cyc (compactSupportCochains₃ S D Λ N) q)
    (hb : ∀ σ, fibre c σ ∈ coboundaryFamily (cellCompactCochains Λ N (Set.univ : Set D)) q) : c ∈ coboundaryFamily (compactSupportCochains₃ S D Λ N) q := by
  cases q with
  | zero =>
    have : c = 0 := by
      funext σ
      exact congrFun (show fibre c σ = 0 from hb σ) ()
    rw [this]; exact zero_mem _
  | succ q =>
    obtain ⟨C, hC, hv⟩ := mem_compactSupport_iff.1 hc.1
    have hker : dif Λ (q + 1) c = 0 := LinearMap.mem_ker.1 hc.2
    set F : Set S := Prod.fst '' C with hF
    let c' : AlexanderSpanierCochain₂ S D N (q + 1) := fun σ => if σ ∈ F then 0 else c σ
    have hc' : c' ∈ cyc (van Λ N (Set.univ : Set (S × D))) (q + 1) := by
      refine ⟨fun p _ => ?_, LinearMap.mem_ker.2 ?_⟩
      · by_cases hp : p.1 ∈ F
        · simp [c', hp]
        · simpa [c', hp] using hv p fun hm => hp ⟨_, hm, rfl⟩
      · funext σ
        by_cases hσ : σ ∈ F
        · have : c' σ = (0 : AlexanderSpanierCochain₂ S D N (q + 1)) σ := by simp [c', hσ]
          rw [dif_congr this, map_zero]
        · have : c' σ = c σ := by simp [c', hσ]
          rw [dif_congr this, hker]
    obtain ⟨b', hb', hdb'⟩ := hE (q + 1) hc'
    have hb2 : ∀ σ, ∃ B : AlexanderSpanierCochain₂ Unit D N q, ∃ K : Set D, IsCompact K ∧ B ∈ cellVanishingCochains Λ N Kᶜ q ∧ dif Λ q B = fibre c σ := by
      intro σ
      obtain ⟨B, hB, h⟩ := hb σ
      obtain ⟨K, hK, hBK⟩ := mem_compact_univ_iff.1 hB
      exact ⟨B, K, hK, hBK, h⟩
    choose B K hK hBK hdB using hb2
    let b : AlexanderSpanierCochain₂ S D N q := fun σ => if σ ∈ F then B σ () else b' σ
    refine ⟨b, mem_compactSupport_iff.2 ⟨{p | p.1 ∈ F ∧ p.2 ∈ K p.1}, ⟨hC.1.subset ?_, fun σ => ?_⟩, fun p hp => ?_⟩, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.1
    · by_cases hσ : σ ∈ F
      · simpa [hσ] using hK σ
      · simp [hσ]
    · by_cases h : p.1 ∈ F
      · have : p.2 ∉ K p.1 := fun hm => hp ⟨h, hm⟩
        simpa [b, h] using hBK p.1 ((), p.2) this
      · simpa [b, h] using hb' p trivial
    · funext σ
      by_cases hσ : σ ∈ F
      · have : b σ = B σ () := by simp [b, hσ]
        rw [dif_congr this]
        exact congrFun (hdB σ) ()
      · have : b σ = b' σ := by simp [b, hσ]
        rw [dif_congr this, hdb']
        simp [c', hσ]


theorem fibreIntegral_eq {n : ℕ} {I₀ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n →ₗ[Λ] N} {c : AlexanderSpanierCochain₂ S D N n} {σ : S}
    (h : fibre c σ ∈ cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) : fiberIntegral I₀ c σ = I₀ ⟨fibre c σ, h⟩ := dif_pos h


theorem fib_of (hA : Acyc) : Fib := by
  intro S D Λ N _ _ _ _ n e I₀ hO
  have hE : IsExactFamily (van Λ N (Set.univ : Set (S × D))) := exact_vanishing_univ hA e
  refine ⟨fun q hq c hc => glue hE hc fun σ => hO.other _ (Or.inl rfl) q hq (fibre_cyc hc σ),
    fun c hc h0 => glue hE hc fun σ => ?_, fun σ v => ?_, fun c hc => ?_⟩
  · have h := fibre_cyc hc σ
    exact hO.inj _ (Or.inl rfl) _ h h.1 (by rw [← fibreIntegral_eq h]; exact h0 σ)
  · classical
    obtain ⟨c₀, hc₀, hm, hI⟩ := hO.sur _ (Or.inl rfl) v
    obtain ⟨K, hK, hv⟩ := mem_compact_univ_iff.1 (hc₀.1)
    let c : AlexanderSpanierCochain₂ S D N n := fun τ => if τ = σ then c₀ () else 0
    have hf : fibre c σ = c₀ := by
      funext u
      simp [fibre, c]
    have hcc : c ∈ cyc (compactSupportCochains₃ S D Λ N) n := by
      refine ⟨mem_compactSupport_iff.2 ⟨{p | p.1 = σ ∧ p.2 ∈ K}, ⟨(Set.finite_singleton σ).subset ?_, fun τ => ?_⟩,
        fun p hp => ?_⟩, LinearMap.mem_ker.2 ?_⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact hp.1
      · by_cases h : τ = σ
        · simpa [h] using hK
        · simp [h]
      · by_cases h : p.1 = σ
        · have hn : p.2 ∉ K := fun hm => hp ⟨h, hm⟩
          simpa [c, h] using hv ((), p.2) hn
        · simp [c, h]
      · funext τ
        by_cases h : τ = σ
        · rw [h]
          have : dif Λ n (fibre c σ) = 0 := by
            rw [hf]
            exact LinearMap.mem_ker.1 hc₀.2
          exact congrFun this ()
        · have : c τ = (0 : AlexanderSpanierCochain₂ S D N n) τ := by simp [c, h]
          rw [dif_congr this, map_zero]
    refine ⟨c, hcc, ?_, fun τ hτ => by simp [c, hτ]⟩
    rw [fibreIntegral_eq (fibre_cyc hcc σ)]
    have : (⟨fibre c σ, fibre_cyc hcc σ⟩ : cyc (cellCompactCochains Λ N (Set.univ : Set D)) n) = ⟨c₀, hc₀⟩ := Subtype.ext hf
    rw [this]
    exact hI
  · obtain ⟨C, hC, hv⟩ := mem_compactSupport_iff.1 hc.1
    refine hC.1.subset fun σ hσ => ?_
    by_contra hn
    apply hσ
    have h := fibre_cyc hc σ
    rw [fibreIntegral_eq h]
    exact hO.vanish _ h (fibre_van hv hn)

end IntegralDuality.FibreIntegration
end
end
section
namespace IntegralDuality.Top

theorem acyc : Acyc := IntegralDuality.SquareZeroAcyclicity.acyc'

theorem hcTop : HcTop := IntegralDuality.SquareZeroAcyclicity.hcTop'

theorem fib : Fib := IntegralDuality.FibreIntegration.fib_of acyc

end IntegralDuality.Top
end
section
open Topology Filter CategoryTheory groupHomology
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CompactSupportCoinvariants
open ArithmeticGroupCohomology.Top (AlexanderSpanierCochain₂ IsFibrewiseOpen Cpc sat Nice IsSec Small IsBox StarHull)
open IntegralDuality.Top
open ArithmeticGroupCohomology.CochainClassMaps (h0e h0e_naturality h0e_symm_naturality delta_one_zero_injective exists_delta_one_zero_eq map_delta_one_zero delta_bijective_of_subsingleton subsingleton_groupHomology_succ_of_shortExact h0_exact h0_inj d_nat)

section abs
variable {Λ Γ : Type} [CommRing Λ] [Group Γ]

theorem hom_sub (X : Rep.{0} Λ Γ) [Subsingleton X.V] (j : ℕ) : Subsingleton (groupHomology X j) := by
  have h : Limits.IsZero ((inhomogeneousChains X).X j) := by
    apply ModuleCat.isZero_of_subsingleton _
  exact ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _ h)

variable {X : ShortComplex (Rep.{0} Λ Γ)} (hX : X.ShortExact)

def Lmap : groupHomology X.X₃ 1 →ₗ[Λ] X.X₁.ρ.Coinvariants :=
  (h0e X.X₁).toLinearMap ∘ₗ (δ hX 1 0 rfl).hom

theorem Lmap_inj (h1 : Subsingleton (groupHomology X.X₂ 1)) : Function.Injective (Lmap hX) :=
  (h0e X.X₁).injective.comp (delta_one_zero_injective hX h1)

theorem Lmap_range (y : X.X₁.ρ.Coinvariants) :
    Representation.Coinvariants.map X.X₁.ρ X.X₂.ρ X.f.hom y = 0 ↔ ∃ x, Lmap hX x = y := by
  constructor
  · intro hy
    have h1 : (map (MonoidHom.id Γ) X.f 0).hom ((h0e X.X₁).symm y) = 0 := by
      rw [h0e_symm_naturality, hy, map_zero]
    obtain ⟨x, hx⟩ := exists_delta_one_zero_eq hX _ h1
    exact ⟨x, by simp [Lmap, hx]⟩
  · rintro ⟨x, rfl⟩
    have h1 := map_delta_one_zero hX x
    have h2 := h0e_naturality X.f ((δ hX 1 0 rfl).hom x)
    rw [h1, map_zero] at h2
    exact h2.symm

theorem Lmap_nat (m : X ⟶ X) (x : groupHomology X.X₃ 1) :
    Lmap hX ((map (MonoidHom.id Γ) m.τ₃ 1).hom x) =
      Representation.Coinvariants.map X.X₁.ρ X.X₁.ρ m.τ₁.hom (Lmap hX x) := by
  simp only [Lmap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [d_nat hX hX m 1 0 rfl x, h0e_naturality]

end abs

variable {S D Λ N Γ : Type} [CommRing Λ] [AddCommGroup N] [Module Λ N] [TopologicalSpace D] [Group Γ] [MulAction Γ S] [MulAction Γ D]
  {ρ : Representation Λ Γ N}
variable {n : ℕ} (d : Dat S D ρ n)

theorem subsingleton_groupHomology_coboundaryQuotientRep (q : ℕ) (hq : q ≤ n) (j : ℕ) (hj : q ≤ j) : Subsingleton (groupHomology (CoboundaryQuotientRep d q) j) := by
  induction q generalizing j with
  | zero =>
    haveI : Subsingleton (CoboundaryQuotientRep d 0).V := by
      constructor
      intro x y
      obtain ⟨c, hc, rfl⟩ := quotientRepMk_surjective x
      obtain ⟨c', hc', rfl⟩ := quotientRepMk_surjective y
      exact (quotientClass_eq_iff_sub_mem _ _).2 (Submodule.sub_mem _ hc hc')
    exact hom_sub _ j
  | succ q ih =>
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact subsingleton_groupHomology_succ_of_shortExact (coboundarySequence_shortExact d (by omega : q ≠ n)) i (d.acC q (i + 1) (by omega)) (ih (by omega) i (by omega))

include d in
theorem subsingleton_groupHomology_finsupp_of_lt (r : ℕ) (hr : n < r) : Subsingleton (groupHomology (Rep.of (finRho S ρ)) r) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 1 := ⟨r - 1, by omega⟩
  exact subsingleton_groupHomology_succ_of_shortExact (seA_shortExact d) j (d.acZ n le_rfl (j + 1) (by omega)) (subsingleton_groupHomology_coboundaryQuotientRep d n le_rfl j (by omega))

theorem coinvariant_class_kernelOp {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {c : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q) :
    cB d (kernelOp φ c) (kernelOp_mem_compactSupport φ hφ.row hφ.col hc) =
      Representation.Coinvariants.map _ _ (kB d hφ (q + 1)).hom (cB d c hc) :=
  congrArg _ (quotientRepMk_congr (kernelOp_differential φ hφ.row d.al c).symm _ _)

include d in
theorem average_kernelOp {φ : S → S → Module.End Λ N} (hφ : IsKer ρ φ) {q : ℕ} {c z : AlexanderSpanierCochain₂ S D N q} (hc : c ∈ compactSupportCochains₃ S D Λ N q)
    (h : d.av q c - z ∈ ng (S := S) (D := D) ρ q) :
    d.av q (kernelOp φ c) - kernelOp φ z ∈ ng (S := S) (D := D) ρ q := by
  have h1 := d.avNat q φ hφ c hc
  have h2 := kernelOp_mem_negligible hφ h
  rw [← kernelOpLinear_apply φ hφ.row, map_sub, kernelOpLinear_apply, kernelOpLinear_apply] at h2
  convert Submodule.add_mem _ h1 h2 using 1
  abel

theorem base {M : Type} [AddCommGroup M] [Module Λ M] {p : ℕ} (hp : p ≠ n)
    (L : M →ₗ[Λ] (CoboundaryQuotientRep d (p + 1)).ρ.Coinvariants) (hi : Function.Injective L)
    (hr : ∀ y, y ∈ CoboundaryCoinvariantsKernel d (p + 1) ↔ ∃ x, L x = y) :
    ∃ e : M ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, ∀ (φ : S → S → Module.End Λ N) (hφ : IsKer ρ φ) (f : M →ₗ[Λ] M),
      (∀ x, L (f x) = Representation.Coinvariants.map _ _ (kB d hφ (p + 1)).hom (L x)) →
      ∀ x z hz z' hz', z' = kernelOp φ z → e x = hmk z hz → e (f x) = hmk z' hz' := by
  obtain ⟨e₁, he₁⟩ := T1 d hp
  let L' : M →ₗ[Λ] CoboundaryCoinvariantsKernel d (p + 1) := L.codRestrict _ fun x => (hr _).2 ⟨x, rfl⟩
  have hb : Function.Bijective L' := by
    refine ⟨fun a b h => hi (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨x, hx⟩ := (hr y.1).1 y.2
    exact ⟨x, Subtype.ext hx⟩
  refine ⟨(LinearEquiv.ofBijective L' hb).trans e₁.symm, ?_⟩
  intro φ hφ f hf x z hz z' hz' hzz he
  subst hzz
  obtain ⟨c, hc, h⟩ := d.avSur p z hz.1
  have e1 : e₁ (hmk z hz) = L' x := by
    rw [← he]; simp
  have e2 : L x = cB d c hc := by
    rw [← he₁ c hc z hz h, e1]; rfl
  have e3 := he₁ _ (kernelOp_mem_compactSupport φ hφ.row hφ.col hc) _ hz' (average_kernelOp d hφ hc h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [e3, coinvariant_class_kernelOp d hφ hc, ← e2, ← hf]
  rfl

def IsNaturalCoboundaryIso {q j p : ℕ} (e : groupHomology (CoboundaryQuotientRep d q) j ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) : Prop :=
  ∀ (φ : S → S → Module.End Λ N) (hφ : IsKer ρ φ) x z hz z' hz', z' = kernelOp φ z → e x = hmk z hz →
    e ((map (MonoidHom.id Γ) (kB d hφ q) j).hom x) = hmk z' hz'

theorem W (j : ℕ) : ∀ m, m + (j + 1) + 1 ≤ n → ∃ e : groupHomology (CoboundaryQuotientRep d (m + (j + 1) + 1)) (j + 1) ≃ₗ[Λ]
    FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) m, IsNaturalCoboundaryIso d e := by
  induction j with
  | zero =>
    intro m hm
    have hX := coboundarySequence_shortExact d (q := m + 1) (by omega)
    obtain ⟨e, he⟩ := base d (p := m) (by omega) (Lmap hX) (Lmap_inj hX (d.acC (m + 1) 1 one_pos))
      (fun y => Lmap_range hX y)
    refine ⟨e, fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnCoboundarySeq d hφ (m + 1)) x) x z hz z' hz' hzz hx
  | succ j ih =>
    intro m hm
    obtain ⟨e', he'⟩ := ih m (by omega)
    have hX := coboundarySequence_shortExact d (q := m + (j + 1) + 1) (by omega)
    have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acC _ (j + 2) (by omega)) (d.acC _ (j + 1) (by omega))
    refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ hφ x z hz z' hz' hzz hx => ?_⟩
    have e1 := d_nat hX hX (kernelOnCoboundarySeq d hφ (m + (j + 1) + 1)) (j + 2) (j + 1) rfl x
    have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
    have e2 := he' φ hφ _ z hz z' hz' hzz hx'
    exact (congrArg e' e1).trans e2

def IsNaturalPoincareDualityIso {r p : ℕ} (e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) : Prop :=
  ∀ (φ : S → S → Module.End Λ N) (F : Rep.of (finRho S ρ) ⟶ Rep.of (finRho S ρ)), IsKer ρ φ →
    IsFinsuppKernelMap φ F →
    ∀ x z z' (hz : z ∈ cyc (cpt ρ Set.univ) p) (hz' : z' ∈ cyc (cpt ρ Set.univ) p),
      z' = kernelOp φ z → e x = hmk z hz → e ((map (MonoidHom.id Γ) F r).hom x) = hmk z' hz'

include d in
theorem iso0 : ∃ e : groupHomology (Rep.of (finRho S ρ)) 0 ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) n, IsNaturalPoincareDualityIso e := by
  obtain ⟨e₂, he₂⟩ := T2 d
  refine ⟨(h0e _).trans e₂.symm, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  subst hzz
  obtain ⟨c, hc, h⟩ := zlift d z hz
  have e1 : e₂ (hmk z hz) = h0e _ x := by
    rw [← hx]; simp
  have e2 := he₂ _ (kernelOp_mem_cocyclesModGerms hφ d.al hc) _ hz' (average_kernelOp d hφ hc.1 h)
  simp only [LinearEquiv.trans_apply]
  rw [LinearEquiv.symm_apply_eq, e2, h0e_naturality, ← e1, he₂ c hc z hz h, cA, cA]
  have e3 := eps_nat d hφ hF (qq _ _ c hc)
  exact (congrArg (Representation.Coinvariants.mk _) e3).symm

include d in
theorem iso1 {p : ℕ} (hp : p + 1 = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) 1 ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  subst hp
  have hX := seA_shortExact d
  have hinj := coinvariants_map_injective (cocycleSequence_shortExact d (p + 1)) (acB d (p + 1 + 1) (by omega) 1 one_pos)
  obtain ⟨e, he⟩ := base d (p := p) (by omega) (Lmap hX)
    (Lmap_inj hX (d.acZ _ le_rfl 1 one_pos)) (fun y => by
      refine Iff.trans ?_ (Lmap_range hX y)
      have comp : ∀ y, Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y =
          Representation.Coinvariants.map (CocycleQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iZC d (p + 1)).hom
            (Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CocycleQuotientRep d (p + 1)).ρ (iBZ d (p + 1)).hom y) := by
        intro y
        obtain ⟨u, rfl⟩ := Representation.Coinvariants.mk_surjective _ y
        obtain ⟨b, hb, rfl⟩ := quotientRepMk_surjective (hP := stB d (p + 1)) (hQ := d.stQ (p + 1)) u
        rfl
      constructor
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y = 0 := h
        rw [comp] at h1
        exact hinj (h1.trans (map_zero _).symm)
      · intro h
        have h1 : Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CocycleQuotientRep d (p + 1)).ρ (iBZ d (p + 1)).hom y = 0 := h
        change Representation.Coinvariants.map (CoboundaryQuotientRep d (p + 1)).ρ (CochainQuotientRep d (p + 1)).ρ (iBC d (p + 1)).hom y = 0
        rw [comp, h1, map_zero])
  refine ⟨e, fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  exact he φ hφ _ (fun x => Lmap_nat hX (kernelOnAugmentationSeq d hφ hF) x) x z hz z' hz' hzz hx

include d in
theorem exists_natural_poincareDuality_iso_add_two {j p : ℕ} (h : p + (j + 1) + 1 = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) (j + 2) ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  subst h
  obtain ⟨e', he'⟩ := W d j p le_rfl
  have hX := seA_shortExact d
  have hb := delta_bijective_of_subsingleton hX (j + 1) (d.acZ _ le_rfl (j + 2) (by omega)) (d.acZ _ le_rfl (j + 1) (by omega))
  refine ⟨(LinearEquiv.ofBijective _ hb).trans e', fun φ F hφ hF x z z' hz hz' hzz hx => ?_⟩
  have e1 := d_nat hX hX (kernelOnAugmentationSeq d hφ hF) (j + 2) (j + 1) rfl x
  have hx' : e' ((δ hX (j + 2) (j + 1) rfl).hom x) = hmk z hz := hx
  have e2 := he' φ hφ _ z hz z' hz' hzz hx'
  exact (congrArg e' e1).trans e2

include d in
theorem exists_natural_poincareDuality_iso (r p : ℕ) (h : r + p = n) :
    ∃ e : groupHomology (Rep.of (finRho S ρ)) r ≃ₗ[Λ] FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p, IsNaturalPoincareDualityIso e := by
  match r, h with
  | 0, h =>
    have hp : p = n := by omega
    subst hp
    exact iso0 d
  | 1, h => exact iso1 d (by omega)
  | j + 2, h => exact exists_natural_poincareDuality_iso_add_two d (by omega)

include d in
theorem hc_van (p : ℕ) (hp : n < p) : Subsingleton (FamilyCohomology (cpt ρ (Set.univ : Set (S × D))) p) := by
  obtain ⟨e, -⟩ := T1 d (p := p) (by omega)
  have hX := coboundarySequence_shortExact d (q := p + 1) (by omega)
  have h1 := acB d (p + 1 + 1) (by omega) 1 one_pos
  have h0 : ∀ g : CoboundaryCoinvariantsKernel d (p + 1), g = 0 := by
    intro g
    obtain ⟨x, hx⟩ := (Lmap_range hX g.1).1 g.2
    apply Subtype.ext
    rw [← hx, show x = 0 from @Subsingleton.elim _ h1 x 0, map_zero]; rfl
  constructor
  intro a b
  apply e.injective
  rw [h0 (e a), h0 (e b)]

theorem poincareDualityHomology_of_hypotheses (hAl : Alg) (hB : Box) (hF : Fib) (hI : CompactCochainAveraging) (hJ : CompactCochainAcyclicity) (hA : Acyc) (hE : Eqv) : PoincareDualityHomology := by
  intro S D Λ N Γ _ _ _ _ _ _ _ ρ n hn r
  obtain ⟨e⟩ := hn.cell
  obtain ⟨I₀, hori, hnat, hsq⟩ := hB D Λ N n e
  obtain ⟨f1, f2, f3, f4⟩ := hF S D Λ N n e I₀ hori
  obtain ⟨av, H⟩ := hI S D Λ N Γ ρ n hn
  choose stC stQ stZ h1 h2 using hJ S D Λ N Γ ρ n hn
  have hV : IsExactFamily (van Λ N (Set.univ : Set (S × D))) := by
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_t2 hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_lc hn
    haveI := ArithmeticGroupCohomology.DiagonalVanishingSplitting.nice_sc hn
    exact exact_vanishing_univ₂ hA e
  let d : Dat S D ρ n :=
    { I₀ := I₀, e := e, nice := hn, al := hAl, isOrientation₂ := hori, box := ⟨hnat, hsq⟩, exV := hV,
      exN := exact_negligible_univ hA hE ρ hn,
      fib1 := f1, fib2 := f2, fib3 := f3, fib4 := f4, av := av, stC := stC, stQ := stQ, stZ := stZ,
      acC := h1, acZ := h2, avAdd := fun q => (H q).1, avSmul := fun q => (H q).2.1,
      avCpt := fun q => (H q).2.2.1, average_translate_sub_mem := fun q => (H q).2.2.2.1, avKer := fun q => (H q).2.2.2.2.1,
      avSur := fun q => (H q).2.2.2.2.2.1, avDif := fun q => (H q).2.2.2.2.2.2.1,
      avNat := fun q => (H q).2.2.2.2.2.2.2 }
  refine ⟨fun hr => ⟨subsingleton_groupHomology_finsupp_of_lt d r hr, hc_van d r hr⟩, fun hr => ?_⟩
  obtain ⟨e', he'⟩ := exists_natural_poincareDuality_iso d r (n - r) (by omega)
  exact ⟨e', fun φ F hφ hF x c c' hc hc' e1 e2 => he' φ F hφ hF x c c' hc hc' e1 e2⟩

end IntegralDuality.CompactSupportCoinvariants
end
end
section
namespace IntegralDuality.Top

theorem poincareDualityHomology_of_acyclic (hAl : Alg) (hB : Box) (hF : Fib) (hI : CompactCochainAveraging) (hJ : CompactCochainAcyclicity) (hA : Acyc) (hE : Eqv) : PoincareDualityHomology :=
  IntegralDuality.CompactSupportCoinvariants.poincareDualityHomology_of_hypotheses hAl hB hF hI hJ hA hE

end IntegralDuality.Top

end
section
noncomputable section
namespace IntegralDuality.Top
theorem indB : CompactCochainAcyclicity := compactCochainAcyclicity_of_top_cohomology hcTop
theorem poincareDualityHomology_holds : PoincareDualityHomology := poincareDualityHomology_of_acyclic alg box fib indA indB acyc eqv
theorem nvA : NvA := nvA_of_alg_of_acyc_of_eqv alg acyc eqv
theorem nvB : NvB := nvB_of alg
theorem kernelPreservesSupports_holds : KernelPreservesSupports := kernelPreservesSupports_of_alg alg
theorem nvC : NvC := nvC_of_kernelPreservesSupports alg nvA nvB kernelPreservesSupports_holds
theorem relativeCohomologyComparison_holds : RelativeCohomologyComparison := brg_of_alg_elem alg IntegralDuality.elem
theorem dual : Dual := dual_of poincareDualityHomology_holds nvC relativeCohomologyComparison_holds kernelPreservesSupports_holds
end IntegralDuality.Top
namespace IntegralDuality
theorem uctDual : UniversalCoefficientDuality := uctDual_of
theorem uctKill : UniversalCoefficientKilling := uctKill_of
end IntegralDuality
end
end
section
open CategoryTheory
open ArithmeticGroupCohomology (funRep funRho)
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace ProductRepNaturality
variable {Γ S Λ : Type} [Group Γ] [MulAction Γ S] [CommRing Λ]
  {V W : Type} [AddCommGroup V] [Module Λ V] [AddCommGroup W] [Module Λ W]
variable {ρ : Representation Λ Γ V} {ρ' : Representation Λ Γ W}
def IsEquivariantFamily (ρ : Representation Λ Γ V) (ρ' : Representation Λ Γ W) (d : S → V →ₗ[Λ] W) : Prop :=
  ∀ (γ : Γ) σ v, d (γ • σ) (ρ γ v) = ρ' γ (d σ v)
end ProductRepNaturality
namespace ProductRepNaturality
open ProductRepNaturality
variable {Γ Y Λ : Type} [Group Γ] [MulAction Γ Y] [CommRing Λ]
section cls
variable {Y' : Type} [MulAction Γ Y'] {𝒜 ℬ : InvariantDownwardFamily Γ Y'} {M : Rep.{0} Λ Γ} {q : ℕ}
theorem cls_ex (f : coch 𝒜 ℬ M q) (h : dCo 𝒜 ℬ M q f = 0) : ∃ x, IsCls f x :=
  ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).1 f).1 h
theorem rep_ex (x : Hy 𝒜 ℬ M q) : ∃ f, IsCls f x := (IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.1 x
theorem cls_eq_iff {f f' : coch 𝒜 ℬ M q} {x x'} (h : IsCls f x) (h' : IsCls f' x') : x = x' ↔ f - f' ∈ boundary₂ 𝒜 ℬ M q :=
  ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.2.1 f f' x x' h h').1
theorem cls_zero : IsCls (0 : coch 𝒜 ℬ M q) 0 := by
  obtain ⟨f, hf⟩ := rep_ex (0 : Hy 𝒜 ℬ M q)
  have := ((IntegralDuality.elem.1 Γ Y' Λ 𝒜 ℬ M q).2.2.1 f f 0 0 hf hf).2.2 0
  simpa using this
end cls
end ProductRepNaturality
end IntegralDuality
end
end
