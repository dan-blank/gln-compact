import Functoriality.TensorProducts.Statements.AssemblyDefs
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FontaineMazurTheory.FieldIsomorphismModules
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands WBC
open SymplecticTransfer (rt)
open AutomorphicRepComparison (Fa IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient AtI)
variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] (σ : K ≃+* L) {n : ℕ}

theorem tau_tau (w : CP L) (z : ℂ) : tau σ w (tau σ w z) = z := by
  rcases tau_or σ w with h | h <;> rw [h] <;> simp

theorem map_tau_tau (w : CP L) (g : GL (Fin n) ℂ) :
    GeneralLinearGroup.map (tau σ w) (GeneralLinearGroup.map (tau σ w) g) = g :=
  Units.ext (Matrix.ext fun a b => tau_tau σ w _)

def th (σ : K ≃+* L) (n : ℕ) : GA L (Fin n) →* GA K (Fin n) := MonoidHom.mk' (cjG σ.symm) (adelicTransport_mul σ.symm)

theorem th_apply (g : GA L (Fin n)) : th σ n g = cjG σ.symm g := rfl

theorem conjugate_realInclusion (w : RP L) (g : GL (Fin n) ℝ) : cjG σ (jR (rpE σ w) g) = jR w g := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
    (map_one (GeneralLinearGroup.map (afH σ)))
  show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ w) g (rpE σ w') =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) w g w'
  simp [Pi.mulSingle_apply]

theorem conjugate_complexInclusion (w : CP L) (g : GL (Fin n) ℂ) :
    cjG σ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := by
  refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
  show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
    Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
  by_cases e : w' = w
  · subst e; simp
  · simp [e]

theorem conjugate_finiteInclusion (w : AdelicSymplecticBasics.Pl L) (g : GL (Fin n) (AdelicSymplecticBasics.Fv K (plE σ w))) :
    cjG σ (finitePlaceEmbeddingGL (plE σ w) g) = finitePlaceEmbeddingGL w (GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom g) := by
  refine Prod.ext (Prod.ext rfl (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w')))) (Loc.gl_ext fun u => ?_)
  have : Loc.cp u (GeneralLinearGroup.map (afH σ) (finitePlaceEmbeddingGL (plE σ w) g).2) =
      GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom (Loc.cp (plE σ u) (finitePlaceEmbeddingGL (plE σ w) g).2) :=
    Units.ext (Matrix.ext fun a b => rfl)
  refine this.trans ?_
  by_cases z : u = w
  · subst z; rw [Loc.cp_jF_snd, Loc.cp_jF_snd]
  · rw [Loc.localComponent_finiteEmbedding_of_ne₂ z, Loc.localComponent_finiteEmbedding_of_ne₂ fun h => z ((plE σ).injective h), map_one]

theorem conjugate_symm_realInclusion (w : RP L) (g : GL (Fin n) ℝ) : cjG σ.symm (jR w g) = jR (rpE σ w) g := by
  rw [← conjugate_realInclusion σ w g, adelicTransport_symm_apply]

theorem conjugate_symm_complexInclusion (w : CP L) (g : GL (Fin n) ℂ) :
    cjG σ.symm (jC w g) = jC (cpE σ w) (GeneralLinearGroup.map (tau σ w) g) := by
  rw [← map_tau_tau σ w g, ← conjugate_complexInclusion σ w, adelicTransport_symm_apply, map_tau_tau]

theorem conjugate_symm_finiteInclusion (w : AdelicSymplecticBasics.Pl L) (g : GL (Fin n) (AdelicSymplecticBasics.Fv L w)) :
    cjG σ.symm (finitePlaceEmbeddingGL w g) = finitePlaceEmbeddingGL (plE σ w) (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g) := by
  have : GeneralLinearGroup.map (completionTransportEquiv σ w).toRingHom (GeneralLinearGroup.map (completionTransportEquiv σ w).symm.toRingHom g) = g :=
    Units.ext (Matrix.ext fun a b => by simp)
  conv_lhs => rw [← this]
  rw [← conjugate_finiteInclusion σ w, adelicTransport_symm_apply]

theorem rightTranslate_comp_conjugate (x : GA L (Fin n)) (φ : GA K (Fin n) → ℂ) :
    rt x (φ ∘ cjG σ.symm) = (rt (cjG σ.symm x) φ) ∘ cjG σ.symm :=
  funext fun g => by simp [rt, adelicTransport_mul]

theorem lieDeriv_comp_conjugate {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* GA L (Fin n)) (X : Matrix (Fin n) (Fin n) 𝕜)
    (φ : GA K (Fin n) → ℂ) : lieDerivativeAlong j X (φ ∘ cjG σ.symm) = (lieDerivativeAlong ((th σ n).comp j) X φ) ∘ cjG σ.symm :=
  funext fun g => by simp [lieDerivativeAlong, adelicTransport_mul, th_apply]

theorem transportSubmodule_eq_map (U : Submodule ℂ (Fa K n)) : FontaineMazurTheory.pu σ U = U.map (LinearMap.funLeft ℂ ℂ (cjG σ.symm)) := rfl

theorem mem_transportSubmodule {U : Submodule ℂ (Fa K n)} {f : Fa L n} : f ∈ FontaineMazurTheory.pu σ U ↔ ∃ φ ∈ U, φ ∘ cjG σ.symm = f := by
  rw [transportSubmodule_eq_map, Submodule.mem_map]; rfl

theorem comp_mem {U : Submodule ℂ (Fa K n)} {φ : Fa K n} (h : φ ∈ U) : φ ∘ cjG σ.symm ∈ FontaineMazurTheory.pu σ U :=
  (mem_transportSubmodule σ).2 ⟨φ, h, rfl⟩

theorem comp_inj {φ ψ : Fa K n} (h : φ ∘ cjG σ.symm = ψ ∘ cjG σ.symm) : φ = ψ :=
  funext fun x => by simpa [adelicTransport_symm_apply] using congrFun h (cjG σ x)

theorem comp_mem_iff {U : Submodule ℂ (Fa K n)} {φ : Fa K n} : φ ∘ cjG σ.symm ∈ FontaineMazurTheory.pu σ U ↔ φ ∈ U := by
  refine ⟨fun h => ?_, comp_mem σ⟩
  obtain ⟨ψ, hψ, e⟩ := (mem_transportSubmodule σ).1 h
  rwa [← comp_inj σ e]

end FontaineMazurTheory.FieldIsomorphismModules
