import Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
import Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.UnitaryStructure
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SplitPlaces
import Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Arc
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap
section abs
variable {H G G1 : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G1] [TopologicalSpace G1]
theorem down {π : URep H} {X : URep G1} {j : G1 →* H} (hX : BoundedIntertwiners X (ur π) j ≠ ⊥)
    (dec : ∀ h, ∃ g c, (∀ a, c * j a = j a * c) ∧ h = c * j g) {A : URep G} {ι : G →* G1}
    (h : BoundedIntertwiners A (ur π) (j.comp ι) ≠ ⊥) : BoundedIntertwiners A (ur X) ι ≠ ⊥ := fun z => h (eq_bot_iff.2 fun S hS => by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hX
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 T0
  refine ContinuousLinearMap.ext fun u => total π {y | ∃ c x, (∀ a, c * j a = j a * c) ∧ y = π.ρ c (T x)} ?_
    ⟨1, x, by simp, ((ur π).one _).symm⟩ hx ?_
  · rintro g _ ⟨c, x, hc, rfl⟩
    obtain ⟨g', c', a, e⟩ := dec (g * c)
    exact Submodule.subset_span ⟨c', X.ρ g' x, a, by rw [hT, ← (ur π).mul, ← (ur π).mul, e]⟩
  · rintro _ ⟨c, x, hc, rfl⟩
    have m : (ur π).L c ∘L T ∈ BoundedIntertwiners X (ur π) j := fun g u => by
      show π.ρ c (T _) = π.ρ _ (π.ρ c _)
      rw [hT, ← (ur π).mul, ← (ur π).mul, hc]; rfl
    have : adjoint ((ur π).L c ∘L T) ∘L S ∈ BoundedIntertwiners A (ur X) ι := fun g u =>
      (congrArg _ (hS g u)).trans (adj_tw _ _ _ (m _) _)
    have := congrArg (fun y => ⟪x, y⟫_ℂ) (DFunLike.congr_fun (z.le this) u)
    simp only [ContinuousLinearMap.comp_apply, adjoint_inner_right, _root_.zero_apply,
      inner_zero_right] at this
    exact this)
theorem hom_comp {A A' : URep G} {π : URep H} {j : G →* H} (h : BoundedIntertwiners A (ur A') (MonoidHom.id G) ≠ ⊥)
    (h' : BoundedIntertwiners A' (ur π) j ≠ ⊥) : BoundedIntertwiners A (ur π) j ≠ ⊥ := by
  have := A.nontriv
  obtain ⟨a, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨x, hx⟩ := hom_co h a
  exact hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_coefficient_eq A A' ha hx) h'
end abs
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem homG_ne_bot_of_occursIn_cusp {G : Type} [Group G] [TopologicalSpace G] (X : URep G) (i : G →* AutomorphicRepresentationsGL.GA K (Fin n)) (D : Dat π) (s0 : D.s = 0)
    {nrm : (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) → ENNReal} (hn : ∀ φ : π.1, ‖D.i φ‖ = (nrm φ.1).toReal) (h : OccursIn X i π.1 nrm) :
    BoundedIntertwiners X (ur D.E) i ≠ ⊥ := by
  obtain ⟨X₀, j, x0, h⟩ := h
  let f : X₀ →ₗᵢ[ℂ] D.E.E := ⟨D.i ∘ₗ (j ∘ₗ X₀.subtype).codRestrict _ fun y => (h _ y.2).1, fun y =>
    (hn _).trans ((congrArg _ (h _ y.2).2.1).trans (by simp))⟩
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 x0
  refine hom_gns X _ i (x := f ⟨y, hy⟩) y0 fun g => ?_
  have : D.E.ρ (i g) (f ⟨y, hy⟩) = f ⟨_, ((h y hy).2.2 g).1⟩ := by
    have := D.eqv (i g) ⟨_, (h y hy).1⟩
    rw [s0, zero_mul, Complex.exp_zero, one_smul] at this
    exact this.symm.trans (congrArg D.i (Subtype.ext ((h y hy).2.2 g).2.symm))
  exact (congrArg _ this).trans (f.inner_map_map _ _)
end gen
section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (A : Arch n (E := E) B)
def qA : (A.I → GL (Fin n) ℂ) →* (CP E → GL (Fin n) ℂ) := MonoidHom.pi fun w =>
  (if A.φ (A.ix w) = coE w then MonoidHom.id _ else GeneralLinearGroup.map (starRingEnd ℂ)).comp
    (Pi.evalMonoidHom (fun _ => GL (Fin n) ℂ) (A.ix w))
def iH : (A.I → GL (Fin n) ℂ) →* AutomorphicRepresentationsGL.GA E (Fin n) := (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (qA A))
theorem iH_eq : iA A = iH A := funext fun g => Prod.ext (Prod.ext rfl (funext fun w => by
  show ite _ _ _ = (ite _ _ _ : _ →* _) (g (A.ix w))
  split_ifs <;> rfl)) rfl
theorem qA_bijective : Bijective (qA A) := by
  have sp : ∀ w : CP E, InfinitePlace.mk (A.φ (A.ix w)) = w.1 := fun w => (A.bij.2 w.1).choose_spec
  have b : Bijective A.ix := ⟨fun w w' e => Subtype.ext (by rw [← sp, ← sp, e]), fun i =>
    ⟨⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk (A.φ i))⟩, A.bij.1 (sp _)⟩⟩
  have c : Bijective (GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ)) :=
    Involutive.bijective fun g => Units.ext (Matrix.ext fun a b => Complex.conj_conj _)
  refine (Bijective.piMap (f := fun w : CP E => ⇑(if A.φ (A.ix w) = coE w then MonoidHom.id _ else
    GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ))) fun w => ?_).comp
    ((Equiv.ofBijective _ b).symm.arrowCongr (Equiv.refl (GL (Fin n) ℂ))).bijective
  split_ifs
  exacts [bijective_id, c]
theorem in_X {π : Cusp E (Fin n)} (D : Dat π) {X : URep (A.I → GL (Fin n) ℂ)} (hX : BoundedIntertwiners X (ur D.E) (iH A) ≠ ⊥) (w : CP E)
    {Y : URep (GL (Fin n) ℂ)} (h : BoundedIntertwiners Y (ur D.E) (jC w) ≠ ⊥) : BoundedIntertwiners Y (ur X)
      ((MulEquiv.ofBijective _ (qA_bijective A)).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) ≠ ⊥ := by
  refine down hX (fun g => ?_) (by
    convert h using 2
    exact MonoidHom.ext fun g => congrArg (fun x => (((1, x), 1) : AutomorphicRepresentationsGL.GA E (Fin n)))
      ((MulEquiv.ofBijective _ (qA_bijective A)).apply_symm_apply _))
  obtain ⟨x, hx⟩ := (qA_bijective A).2 g.1.2
  refine ⟨x, (1, g.2), fun a => Prod.ext (by simp) (by simp [iH]), Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_⟩
  · exact absurd u.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · simp [iH, hx]
  · simp [iH]
end cm
end UnitaryTraceComparison.Arc
