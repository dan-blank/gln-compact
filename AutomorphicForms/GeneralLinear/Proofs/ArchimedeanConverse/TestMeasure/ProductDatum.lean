import AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TestMeasure.LocalDatum

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestMeasureTypes
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

open GeneralLinearForms.Proofs₂.LocalWhittakerTest

theorem cpt_aux' (B : St_base) {J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))}
    (hJ : ∀ v, IsCompact (J v : Set (GL (Fin m) (v.adicCompletion k)))) (T : Finset (Pl k)) :
    ∃ C : Set (G k m), IsCompact C ∧ ∀ f : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k), (∀ v ∈ T, f v ∈ J v) →
      ∃ x ∈ C, glInfiniteComponent x = 1 ∧ (∀ v ∈ T, gv v x = f v) ∧ ∀ v ∉ T, gv v x = 1 := by
  have c := B.cmp k m
  induction T using Finset.induction_on with
  | empty => exact ⟨{1}, isCompact_singleton, fun f _ => ⟨1, rfl, map_one _, by simp, fun v _ => map_one _⟩⟩
  | insert w T hw ih =>
    obtain ⟨C, hC, h⟩ := ih
    refine ⟨(finitePlaceEmbedding w '' (J w : Set (GL (Fin m) (w.adicCompletion k)))) * C, ((hJ w).image (jFin_cont B w)).mul hC, fun f hf => ?_⟩
    obtain ⟨x, hx, h0, h1, h2⟩ := h f fun v hv => hf v (Finset.mem_insert_of_mem hv)
    refine ⟨finitePlaceEmbedding w (f w) * x, Set.mul_mem_mul ⟨f w, hf w (Finset.mem_insert_self _ _), rfl⟩ hx, ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rw [map_mul, (c.jF _ _).1, h0, one_mul]
    · rw [map_mul]
      rcases Finset.mem_insert.1 hv with e | hv
      · cases e; rw [(c.jF _ _).2.1, h2 _ hw, mul_one]
      · have : v ≠ w := fun e => hw (e ▸ hv)
        rw [(c.jF w _).2.2 v this, one_mul, h1 v hv]
    · rw [Finset.mem_insert, not_or] at hv
      rw [map_mul, (c.jF w _).2.2 v hv.1, one_mul, h2 v hv.2]

def XX (S : Finset (Pl k)) (J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))) : Subgroup (G k m) where
  carrier := {x | IsTrivialOffPlaces S x ∧ ∀ u ∈ S, gv u x ∈ J u}
  mul_mem' := fun {a b} ha hb => ⟨⟨by rw [map_mul, ha.1.1, hb.1.1, one_mul], fun v hv => by rw [map_mul, ha.1.2 v hv, hb.1.2 v hv, one_mul]⟩,
    fun u hu => by rw [map_mul]; exact (J u).mul_mem (ha.2 u hu) (hb.2 u hu)⟩
  one_mem' := ⟨⟨map_one _, fun v _ => map_one _⟩, fun u _ => by rw [map_one]; exact (J u).one_mem⟩
  inv_mem' := fun {a} ha => ⟨⟨by rw [map_inv, ha.1.1, inv_one], fun v hv => by rw [map_inv, ha.1.2 v hv, inv_one]⟩,
    fun u hu => by rw [map_inv]; exact (J u).inv_mem (ha.2 u hu)⟩
theorem mem_productSubgroup_iff {S : Finset (Pl k)} {J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))} {x : G k m} :
    x ∈ XX S J ↔ IsTrivialOffPlaces S x ∧ ∀ u ∈ S, gv u x ∈ J u := Iff.rfl

variable {S : Finset (Pl k)} {M : (Ad k)ˣ} {J : ∀ v : Pl k, Subgroup (GL (Fin m) (v.adicCompletion k))}
  {c : ∀ v : Pl k, GL (Fin m) (v.adicCompletion k) → ℂ}

theorem isCompact_XX (B : St_base) (h : ∀ u, IsCompact (J u : Set (GL (Fin m) (u.adicCompletion k)))) : IsCompact (XX S J : Set (G k m)) := by
  have hc := B.cmp k m
  obtain ⟨C, hC, hf⟩ := cpt_aux' B h S
  refine hC.of_isClosed_subset ?_ fun x hx => ?_
  · have e : (XX S J : Set (G k m)) = (glInfiniteComponent ⁻¹' {1}) ∩ (⋂ v, ⋂ (_ : v ∉ (S : Set (Pl k))), gv v ⁻¹' {1}) ∩ ⋂ u ∈ S, gv u ⁻¹' (J u : Set _) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, mem_productSubgroup_iff, IsTrivialOffPlaces, IsTrivialOff]
    rw [e]
    refine ((isClosed_singleton.preimage hc.cont.1).inter (isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_singleton.preimage (hc.cont.2.2 v))).inter
      (isClosed_biInter fun u _ => (h u).isClosed.preimage (hc.cont.2.2 u))
  · obtain ⟨y, hy, y0, y1, y2⟩ := hf (fun v => gv v x) hx.2
    have : x = y := hc.ext _ _ (by rw [y0, hx.1.1]) fun v => by
      by_cases hv : v ∈ S
      · exact (y1 v hv).symm
      · rw [y2 v hv]; exact hx.1.2 v (by simpa using hv)
    rw [this]; exact hy

end GeneralLinearForms.Proofs₂.TestMeasureTypes
