import Functoriality.AdmissibleClasses.ExactLifts.Statement
import Functoriality.AdmissibleClasses.Statements.AlternatingA5
open NumberField Filter Complex
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.E
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N (wS IndS CharacterSystemRestriction IsExactInduction IsExactBaseChange₂ AIx BCx)
open AdmissibleField.In (isobaricFamily ResInf IndInf ResFin IndFin atEm cjC)
open TotallyRealFunctoriality (ofUnitaryCusp realParameterOfSum coI)
open InfinitePlace ComplexEmbedding
namespace AdmissibleFieldClauses
section
variable {k K : Fld} [NumberField k] [NumberField K]
theorem exists_isWeakInduction_character (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (χ : Hecke K) (u : UH χ) :
    ∃ M : Isob k, AutomorphicTensorProduct.Unit M ∧ IsWeakAutomorphicInduction h (CMBaseChange.heckeCharIsobaric χ) M := by
  have uc : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric χ) := fun π m => by
    rw [Multiset.mem_singleton.1 m]
    exact (Hecke.unitary_iff χ).2 u
  obtain ⟨M, x⟩ := a _ uc
  exact ⟨M, x.1, (H.xw k K h M _).1 uc x⟩
theorem resInf (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) {A : Isob k} {A' : Isob K} (u : AutomorphicTensorProduct.Unit A) (x : IsExactBaseChange₂ K A A') :
    ResInf h (isobaricFamily A) (isobaricFamily A') :=
  ArchimedeanWeilGroup.infAll.2.1 k K h (exists_isWeakInduction_character H h a) A A' u x.1 ((H.xw k K h A A').2.1 u x)
theorem conjParameter_conjParameter₄ (X : Multiset (ℤ × ℂ)) : cjC (cjC X) = X := by simp [cjC, Multiset.map_map]
theorem conjParameter_restrictRealComplex (X : Multiset (SymmetricPowerDeduction.RI × ℝ)) : cjC (restrictRealParameterToComplex X) = restrictRealParameterToComplex X := by
  induction X using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, cjC]
  | cons a X ih =>
    have e : restrictRealParameterToComplex (a ::ₘ X) = restrictRealParameterToComplex {a} + restrictRealParameterToComplex X := by simp [restrictRealParameterToComplex, Multiset.cons_bind]
    have c : ∀ P Q, cjC (P + Q) = cjC P + cjC Q := fun P Q => Multiset.map_add ..
    rw [e, c, ih]
    congr 1
    obtain ⟨r, x⟩ := a
    rcases r with ⟨ε, t⟩ | ⟨n, t⟩
    · simp [restrictRealParameterToComplex, cjC]
    · simp [restrictRealParameterToComplex, cjC]
      exact Multiset.pair_comm ..
theorem at_real (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) (w : RP k) (e : mk t = w.1) : atEm φ t = restrictRealParameterToComplex (φ.re w) := by
  have hh : (mk t).IsReal := e ▸ w.2
  rw [atEm, dif_pos hh]
  congr 2
  exact Subtype.ext e
theorem at_emb (φ : TotallyRealAndCMFunctoriality.Fam k) (w : CP k) : atEm φ w.1.embedding = φ.co w := by
  have e : mk w.1.embedding = w.1 := mk_embedding _
  have hh : ¬ (mk w.1.embedding).IsReal := by rw [e]; exact not_isReal_iff_isComplex.2 w.2
  rw [atEm, dif_neg hh, if_pos (by rw [e])]
  congr 1
  exact Subtype.ext e
theorem at_conj (φ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm φ (conjugate t) = cjC (atEm φ t) := by
  have e : mk (conjugate t) = mk t := mk_conjugate_eq t
  by_cases r : (mk t).IsReal
  · rw [at_real φ t ⟨_, r⟩ rfl, at_real φ _ ⟨_, r⟩ e, conjParameter_restrictRealComplex]
  · have c := not_isReal_iff_isComplex.1 r
    have ne : conjugate t ≠ t := fun q => r (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 q))
    have key : ∀ u : k →+* ℂ, ∀ hu : ¬ (mk u).IsReal, u = (mk u).embedding → atEm φ (conjugate u) = cjC (atEm φ u) := fun u hu q => by
      have e' : mk (conjugate u) = mk u := mk_conjugate_eq u
      have ne' : conjugate u ≠ u := fun z => hu (isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 z))
      rw [atEm, dif_neg (e' ▸ hu), if_neg (by rw [e', ← q]; exact ne'), atEm, dif_neg hu, if_pos q]
      congr 2
      exact Subtype.ext e'
    rcases embedding_mk_eq t with q | q
    · exact key t r q.symm
    · have := key (conjugate t) (e ▸ r) (by rw [e, q])
      rw [show conjugate (conjugate t) = t from star_star t] at this
      rw [this, conjParameter_conjParameter₄]
theorem at_res (h : k ≤ K) {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam K} (r : ResInf h φ ψ) (t : K →+* ℂ) :
    atEm ψ t = atEm φ (t.comp (incl h)) := by
  by_cases q : (mk t).IsReal
  · have q' : (mk (t.comp (incl h))).IsReal := isReal_mk_iff.2 ((isReal_mk_iff.1 q).comp _)
    rw [at_real ψ t ⟨_, q⟩ rfl, at_real φ _ ⟨_, q'⟩ rfl, r.1 ⟨_, q'⟩ ⟨_, q⟩ rfl]
  · have c := not_isReal_iff_isComplex.1 q
    have e0 : atEm ψ (mk t).embedding = atEm φ ((mk t).embedding.comp (incl h)) := (at_emb ψ ⟨_, c⟩).trans (r.2 ⟨_, c⟩)
    rcases embedding_mk_eq t with e | e
    · rwa [e] at e0
    · rw [e, show (conjugate t).comp (incl h) = conjugate (t.comp (incl h)) from rfl, at_conj, at_conj] at e0
      rw [← conjParameter_conjParameter₄ (atEm ψ t), e0, conjParameter_conjParameter₄]
theorem infinitesimalCharacter_isobaric_eq (A : Isob k) (t : k →+* ℂ) : isobaricInfinitesimalCharacter A t = pz (atEm (isobaricFamily A) t) := by
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, ArchimedeanWeilGroup.WeakInductionArchExactness.atEm_eq]
theorem ewB (H : AdmissibleField.Prerequisites₂) (h : k ≤ K) (a : AIx k K) (b : BCx k K) (A : Isob k) (u : AutomorphicTensorProduct.Unit A) : ∃ A' : Isob K, AutomorphicTensorProduct.Unit A' ∧
    rank A' = rank A ∧ (∀ φ, isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h))) ∧
    ∀ w, SphI A (und h w) → SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  obtain ⟨A', x⟩ := b A u
  have w := (H.xw k K h A A').2.1 u x
  refine ⟨A', x.1, BaseChangeAndInduction.rank_eq_of_weakBaseChange H.I.glob w, fun φ => ?_, fun v s => SolubleTowers.MixedArtinSystems.spherical_and_satake_baseChange H.I H.Z h u x.1 x.2 v s⟩
  rw [infinitesimalCharacter_isobaric_eq, infinitesimalCharacter_isobaric_eq, at_res h (resInf H h a u x)]
end
end AdmissibleFieldClauses
end AdmissibleClasses.E
