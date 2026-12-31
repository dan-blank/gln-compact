import ArtinConjecture.GaloisFields.Assembly.MainTheorems.ArchimedeanWeilWeights
import ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
import Functoriality.Statements.ArchimedeanParameters.StandardModules
import Functoriality.Statements.AutomorphicForms.CentralCharacter.Main
import Functoriality.Statements.AutomorphicForms.Parameters.CapelliOperators

set_option autoImplicit false
open NumberField NumberField.InfinitePlace Matrix AutomorphicRepresentation
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.InducedSatakeParameters

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem ex_e (τ : K →+* ℂ) : Nonempty ((InfinitePlace.mk τ).Completion ≃+* ℝ) ∨
    ∃ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e ∧ ∀ y : K, e (algebraMap K _ y) = τ y := by
  by_cases h : (InfinitePlace.mk τ).IsReal
  · exact .inl ⟨Completion.ringEquivRealOfIsReal h⟩
  · obtain ⟨e0, he0⟩ := RamanujanSelberg.exists_adelicModelComparison K 1
    obtain ⟨E, cE, hE, -⟩ := ArchimedeanWeilGroup.ArchStandardModuleDictionary.ex_co he0 τ h
    exact .inr ⟨E, cE, hE⟩

theorem not_real {τ : K →+* ℂ} (h : ¬ ArchimedeanWeilGroup.IsRealEmbedding τ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ) : False := by
  have h' : (InfinitePlace.mk τ).IsComplex := not_isReal_iff_isComplex.1 fun r => h (isReal_mk_iff.1 r)
  exact RamanujanSelberg.AdelicModelIsomorphism.no_real_complex e (Completion.ringEquivComplexOfIsComplex h')

theorem aut_smooth {φ : AutomorphicRepresentation.AdelicFunction K n} (hφ : AutomorphicRepresentation.IsAut φ) (w : InfinitePlace K) :
    (∀ e : w.Completion ≃+* ℝ, RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ) ∧
    ∀ e : w.Completion ≃+* ℂ, Continuous e → RamanujanSelberg.SmoothAt (RamanujanSelberg.infinitePlaceEmbedding w e) φ := by
  obtain ⟨e0, he0⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hA⟩ := AutomorphicRepComparison.e0 K n e0 he0
  let φ' : AutomorphicRepComparison.Fa K n := fun x => φ (e0.symm x)
  have e' : φ' ∘ e0 = φ := funext fun g => congrArg φ (e0.symm_apply_apply g)
  have sm : RankinSelbergTheory.Sm φ' := ((AutomorphicRepComparison.e1 AutomorphicRepComparison.e0 K n e0 he0 φ').2.1.1 (by rw [e']; exact hφ)).1.sm
  have gd := (hA fun _ _ j => AutomorphicRepComparison.CapelliOperators.Good j).2 AutomorphicRepComparison.CapelliOperators.good w
  have hs : Function.Surjective e0.toMulEquiv.toMonoidHom := e0.surjective
  refine ⟨fun e => ?_, fun e ce => ?_⟩
  · have := (RamanujanSelberg.AdelicModelIsomorphism.smooth_nat (ε := e0.toMulEquiv.toMonoidHom) (j := RamanujanSelberg.infinitePlaceEmbedding w e) hs φ').2 ((gd.1 e).sa φ' sm)
    exact e' ▸ this
  · have := (RamanujanSelberg.AdelicModelIsomorphism.smooth_nat (ε := e0.toMulEquiv.toMonoidHom) (j := RamanujanSelberg.infinitePlaceEmbedding w e) hs φ').2 ((gd.2 e ce).sa φ' sm)
    exact e' ▸ this

theorem complexCharacter_conj₄ (l : ℤ) (u : ℂ) {x : ℂ} (h : x ≠ 0) : ArchimedeanLanglandsParameter.complexQuasiCharacter l u (starRingEnd ℂ x) = ArchimedeanLanglandsParameter.complexQuasiCharacter (-l) u x := by
  have : (‖x‖ : ℂ) ≠ 0 := by simpa using h
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, Complex.norm_conj, _root_.zpow_neg, ← _root_.inv_zpow]
  congr 2
  rw [inv_div, div_eq_div_iff this h, mul_comm, Complex.mul_conj', _root_.sq]

theorem comp_cj_mem_prin_neg {l : Fin n → ℤ} {u : Fin n → ℂ} {f : GL (Fin n) ℂ → ℂ}
    (hf : f ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a)) :
    (fun g => f (RamanujanSelberg.cj n g)) ∈ AutomorphicRepresentationsGL.principalSeriesKFinite fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l a) (u a) :=
  AutomorphicRepresentationsGL.Loc.mem_prin_congr (fun i x hx => complexCharacter_conj₄ _ _ hx) (AutomorphicRepresentationsGL.Loc.comp_cjG_mem_prin hf)

theorem receives_conj (π : AutomorphicRepresentation.Rep K n) (v : InfinitePlace K) (E : v.Completion ≃+* ℂ) (l : Fin n → ℤ) (u : Fin n → ℂ)
    (h : π.Receives (RamanujanSelberg.infinitePlaceEmbedding v E) (ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (l a) (u a))) :
    π.Receives (RamanujanSelberg.infinitePlaceEmbedding v (E.trans starRingAut)) (ArchimedeanLanglandsParameter.principalSeries fun a => ArchimedeanLanglandsParameter.complexQuasiCharacter (-l a) (u a)) := by
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison K n
  obtain ⟨hU, H2⟩ := AutomorphicRepComparison.e2 AutomorphicRepComparison.e0 K n e he
  obtain ⟨W, hw⟩ := hU π.W
  obtain ⟨V, hv⟩ := hU π.V
  have rc := (H2 W V).2.2 π hw hv
  refine (rc.2.1 ℂ _ _).2 ?_
  have h' := (rc.2.1 ℂ _ _).1 h
  have ej : e.toMulEquiv.toMonoidHom.comp (RamanujanSelberg.infinitePlaceEmbedding v (E.trans starRingAut)) =
      (e.toMulEquiv.toMonoidHom.comp (RamanujanSelberg.infinitePlaceEmbedding v E)).comp (RamanujanSelberg.cj n) :=
    MonoidHom.ext fun g => congrArg e (RamanujanSelberg.AdelicModelIsomorphism.jInf_conj v E g)
  rw [ej]
  rw [(ArchimedeanWeilGroup.local_dictionary.1 ℂ n _).1] at h' ⊢
  refine ArchimedeanWeilGroup.ArchStandardModuleDictionary.receives_comp_conj _ (fun f hf => ?_) (fun f hf => ?_) h'
  · have := comp_cj_mem_prin_neg (l := fun a => -l a) (u := u) hf
    simp only [neg_neg] at this
    exact this
  · exact comp_cj_mem_prin_neg (l := l) (u := u) hf

end ArtinGaloisProofs.InducedSatakeParameters
