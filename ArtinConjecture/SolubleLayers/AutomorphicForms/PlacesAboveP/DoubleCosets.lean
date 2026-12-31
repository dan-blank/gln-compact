import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.StandardData
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMap
noncomputable section
open Filter Topology NumberField
namespace ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces
open PadicHodge (Γ Qp)
open ArtinGalois.Z (FiniteAdeles₈ auxiliaryObject₂)
open Z.K (embOf padicEmb)
variable {p : ℕ} [hp : Fact p.Prime] {B : Z.Base p} {K : IntermediateField ℚ Qb} [NumberField K] {x y : GQ}

variable (B K) in
def pl (x : GQ) : RamanujanSelberg.Pl K := C.Zeta.pl K (B.inducedPlace x)

theorem induces : Z.K.Induces B.ι (embOf K x) (pl B K x) := fun a => (B.ind_inducedPlace x _).trans <| by
  rw [← PadicComplex.norm_extends, B.coe_emb]; rfl

theorem mul_loc (s) : x * B.loc x s = B.loc 1 s * x := by
  have := B.loc_mul_left 1 x s
  rw [one_mul] at this
  rw [this]; group

theorem place_eq_iff_doubleCoset : pl B K x = pl B K y ↔ ∃ s, ∃ h ∈ K.fixingSubgroup, x = B.loc 1 s * y * h := by
  have : pl B K x = pl B K y ↔ ∃ h ∈ K.fixingSubgroup, h • B.inducedPlace x = B.inducedPlace y := C.Zeta.place_eq_iff_exists_smul K
  rw [this, exists_comm]
  refine exists_congr fun h => ?_
  rw [show h • B.inducedPlace x = _ from (B.inducedPlace_mul x h⁻¹).symm, B.inducedPlace_eq_iff]
  simp only [mul_loc, mul_inv_eq_iff_eq_mul, exists_and_left]

variable {𝒦 : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] 𝒦]

theorem closedEmb {F : Type} [NormedField F] [CompleteSpace F] {e : F →+* ℂ_[p]} (c : Continuous e) (h : ∀ a b, ‖e a‖ ≤ ‖e b‖ ↔ ‖a‖ ≤ ‖b‖) :
    IsClosedEmbedding e := by
  refine (Metric.isUniformEmbedding_iff.2 ⟨e.injective, uniformContinuous_addMonoidHom_of_continuous c, fun ε ε0 => ?_⟩).isClosedEmbedding
  have : ‖(p : F)‖ < 1 := by
    rw [← norm_one (α := F), ← not_le, ← h, map_natCast, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap', map_one, norm_one, not_le]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ε0 this
  refine ⟨‖e (p ^ n)‖, norm_pos_iff.2 (by simp [hp.out.ne_zero]), fun {a b} k => ?_⟩
  rw [dist_eq_norm] at k ⊢
  rw [← map_sub] at k
  exact ((h _ _).1 k.le).trans_lt (by rwa [norm_pow])

structure IsCompletionIso (E : (pl B K x).adicCompletion K ≃+* 𝒦) : Prop where
  homeo : IsHomeomorph E
  eq : ∀ a : K, (E (algebraMap K _ a) : Qp p) = B.emb x a
  le : ∀ a, ‖(E a : Qp p)‖ ≤ 1 ↔ ‖a‖ ≤ 1

theorem exists_completionIso (fix : ∀ s, s ∈ 𝒦.fixingSubgroup ↔ B.loc x s ∈ K.fixingSubgroup) : ∃ E : (pl B K x).adicCompletion K ≃+* 𝒦, IsCompletionIso E := by
  replace fix (s) : s ∈ 𝒦.fixingSubgroup ↔ ∀ a : K, s (B.emb x a) = B.emb x a :=
    (fix s).trans (forall_congr' fun a => by rw [← B.emb_loc]; exact (B.emb x).injective.eq_iff.symm)
  obtain ⟨e, c, he, le, -⟩ := Z.K.padicEmb_spec (induces (B := B) (K := K) (x := x))
  replace le (a b) := (le a b).trans Valued.toNormedField.norm_le_iff.symm
  replace he (a : K) := (he a).trans (B.coe_emb x a).symm
  have ce := closedEmb c le
  let i : 𝒦 →+* ℂ_[p] := (algebraMap (Qp p) _).comp 𝒦.val.toRingHom
  have := FiniteDimensional.complete ℚ_[p] 𝒦
  have ci : IsClosedEmbedding i := (AddMonoidHomClass.isometry_of_norm i fun a => PadicComplex.norm_extends p a.1).isClosedEmbedding
  have eq : e.fieldRange = i.fieldRange := by
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨a, rfl⟩
    · exact ((pl B K x).denseRange_algebraMap K).induction_on a (ci.isClosed_range.preimage c) fun a =>
        ⟨⟨B.emb x a, (InfiniteGalois.fixedField_fixingSubgroup 𝒦).le fun s => (fix s).1 s.2 a⟩, (he a).symm⟩
    let F : IntermediateField ℚ_[p] (Qp p) := (e.fieldRange.comap (algebraMap (Qp p) _)).toIntermediateField fun q =>
      (Padic.denseRange_ratCast p).induction_on q (ce.isClosed_range.preimage (continuous_algebraMap ℚ_[p] ℂ_[p])) fun q => by
        rw [map_ratCast]; exact SubfieldClass.ratCast_mem _ _
    exact (InfiniteGalois.fixedField_fixingSubgroup F).le (x := a.1) fun s => (fix s).2 (fun b => s.2 ⟨_, _, he b⟩) a
  obtain ⟨E, hE⟩ : ∃ E : _ ≃+* 𝒦, ∀ a, i (E a) = e a := ⟨(e.rangeRestrictFieldEquiv.trans (.subfieldCongr eq)).trans i.rangeRestrictFieldEquiv.symm,
    fun a => i.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  refine ⟨E, isHomeomorph_iff_isEmbedding_surjective.2 ⟨ci.1.of_comp_iff.1 ((funext hE : i ∘ E = e) ▸ ce.1), E.surjective⟩,
    fun a => (algebraMap (Qp p) ℂ_[p]).injective ((hE _).trans (he a)), fun a => ?_⟩
  have : ‖e a‖ ≤ ‖e 1‖ ↔ ‖a‖ ≤ ‖(1 : (pl B K x).adicCompletion K)‖ := le a 1
  rw [map_one, norm_one, norm_one, ← hE] at this
  rwa [← PadicComplex.norm_extends]

variable {E : (pl B K x).adicCompletion K ≃+* 𝒦}

end ArtinSoluble.X.PlacesAboveP₂.DoubleCosetPlaces
