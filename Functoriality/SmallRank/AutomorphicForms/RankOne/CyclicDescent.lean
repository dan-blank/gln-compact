import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
open NumberField IsDedekindDomain Matrix Filter Topology Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Lift
open AutomorphicRepresentationsGL WeilDeligneTheory WeilDeligneTheory.F CharactersWithLocalConditions AutomorphyLiftingStatement LocalCoefficients.BaseChangeRankOne
section
variable {K : Type} [Field K] [NumberField K]
theorem split_co (z : CP K → ℂˣ) : (((1, z), 1) : IdeleGroup₃ K) = ∏ w, iE w.1.embedding (z w) := by
  let i : (CP K → ℂˣ) →* IdeleGroup₃ K := (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)
  show i z = _
  conv_lhs => rw [← univ_prod_mulSingle z, map_prod]
  exact prod_congr rfl fun w _ => by rw [iE, embeddingCases_complex]; rfl
theorem iE_mem_C0 (φ : K →+* ℂ) (z) : iE φ z ∈ ClassFieldsTheory.C0 K := ⟨iE_snd_eq_one φ z, fun w => by
  rcases emb_tri φ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [iE, embeddingCases_real]
    by_cases e : w = w'
    · subst e; simp [iR]
    · simp [iR, e]
  · rw [iE, embeddingCases_complex]; simp [iC]
  · rw [iE, embeddingCases_conj]; simp [iC]⟩
end
variable {k k' : Fld} [NumberField k] [NumberField k']
def nN (h : k ≤ k') : IdeleGroup₃ k' →* IdeleGroup₃ k := letI := (incl h).toAlgebra; nmI k
theorem nN_div (h : k ≤ k') (x) : nN h x / ClassFieldsTheory.B.nI h x ∈ ClassFieldsTheory.C0 k := by
  let _ := (incl h).toAlgebra
  show x ∈ (ClassFieldsTheory.C0 k).comap (nN h / ClassFieldsTheory.B.nI h)
  rw [idele_eq_real_mul_complex_mul_finite₂ x, split_co]
  refine mul_mem (mul_mem (prod_mem fun w _ => ?_) (prod_mem fun w _ => ?_)) ?_ <;>
    rw [Subgroup.mem_comap, MonoidHom.div_apply]
  · rw [ClassFieldsTheory.B.ideleNormMap_realIdele, show nN h (atR w _) = _ from relativeIdeleNorm_realInclusion w (reBelow h w) rfl _]
    exact (div_self' (iR (reBelow h w) _)).symm ▸ one_mem _
  · rw [show nN h _ = _ from relativeIdeleNorm_embeddingInclusion _ _, iE, iE, embeddingCases_complex, show ClassFieldsTheory.B.nI h (iC w _) = 1 from ClassFieldsTheory.B.ideleNormMap_complex_eq_one _, div_one]
    exact iE_mem_C0 _ _
  · rw [show nN h (1, x.2) = ClassFieldsTheory.B.nI h (1, x.2) from idele_ext₃ ?_ fun v => Units.ext ?_, div_self']
    · exact one_mem _
    · refine (congrArg Prod.fst (idele_ext_embeddingComponent (x := nN h (1, x.2)) (y := (1, (nN h (1, x.2)).2)) (fun τ => ?_) rfl)).trans ?_
      · simp [nN, embeddingComponent_nmI, embeddingComponent_eq_one_of_fst_eq_one (x := (1, _)) rfl]
      · rw [ClassFieldsTheory.B.ideleNormMap_fst]; ext <;> simp
    · rw [ClassFieldsTheory.B.finiteComponent_ideleNormMap, Units.coe_prod]
      refine (congrArg (fun y : (FiniteAdeles₄ k)ˣ => ev v y.val) (relativeIdeleNorm_finite _)).trans ((eval_finiteAdeleNorm _).trans (prod_congr
        (Finset.ext fun w => mem_placesOver_iff₃.trans (mem_plOver h v).symm) fun w hw => ?_))
      rw [ClassFieldsTheory.B.localNormAtPlace, dif_pos hw, localNorm_eq (isContinuousExtension_placesOverHom ⟨w, hw⟩)]; rfl
theorem C0_le (h : k ≤ k') : ClassFieldsTheory.C0 k ≤ (nN h).range := fun a ha => by
  let _ := (incl h).toAlgebra
  have e : ∀ τ z, iE τ z ∈ (nN h).range := fun τ z => by
    obtain ⟨φ, e⟩ := CharactersWithLocalConditions.exists_ext k τ
    exact ⟨iE (φ.comp (algebraMap k' Qb)) z, (relativeIdeleNorm_embeddingInclusion _ _).trans (congrArg (iE · z) (RingHom.ext e))⟩
  rw [idele_eq_real_mul_complex_mul_finite₂ a, split_co, ha.1]
  refine mul_mem (mul_mem (prod_mem fun v _ => ?_) (prod_mem fun w _ => e _ _)) (one_mem _)
  have t0 : ((√(a.1.1 v) : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 (ha.2 v)).ne'
  convert e v.1.embedding (Units.mk0 _ t0) using 1
  rw [iE, embeddingCases_real]
  exact congrArg (iR v) (Units.ext (by simp [(ha.2 v).le]))
theorem nN_range (G : GalOver k k') (a) : a ∈ NmI k k' ↔ a ∈ (nN G.1).range := by
  rw [ClassFieldsTheory.B.mem_normIdeles_iff_mem_range_sup (h := G.1) G]
  refine ⟨fun H => (sup_le ?_ (C0_le G.1) : _ ≤ (nN G.1).range) H, ?_⟩
  · rintro _ ⟨x, rfl⟩
    simpa using div_mem (⟨x, rfl⟩ : nN G.1 x ∈ (nN G.1).range) (C0_le G.1 (nN_div G.1 x))
  · rintro ⟨x, rfl⟩
    simpa using mul_mem (Subgroup.mem_sup_right (nN_div G.1 x)) (Subgroup.mem_sup_left (S := (ClassFieldsTheory.B.nI G.1).range) (x := ClassFieldsTheory.B.nI G.1 x) ⟨x, rfl⟩)
variable {d : ℕ} {σ : k' ≃+* k'} {η : Hecke k}
end LocalCoefficients.Lift
