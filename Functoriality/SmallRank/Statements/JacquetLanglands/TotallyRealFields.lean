import Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Functoriality.SmallRank.AutomorphicForms.JacquetLanglands.HolomorphicFormsSubspace
import Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.ConvolutionOperators
import Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Functoriality.SmallRank.Statements.JacquetLanglands.ParallelWeightTwo
import Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.OneDimensionalConstituents
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.Main
import Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.IteratedIntegration
section
open NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
noncomputable section
namespace QuaternionJacquetLanglands
def ForAllQuaternionDegreeGtOne (P : ∀ (F : Type) [Field F] [NumberField F], Quat F → Prop) : Prop :=
  ForAllTotallyRealQuaternion fun F _ _ Q => 1 < Module.finrank ℚ F → P F Q
def GlobalJacquetLanglands : Prop := ForAllQuaternionDegreeGtOne fun _ _ _ Q => ∀ σ, Const Q.Γ σ → ¬ FactorsThroughDet σ → ∃ π, IsJacquetLanglandsTransfer σ π
def JacquetLanglandsIso : Prop := ForAllQuaternionDegreeGtOne fun F _ _ Q => ∀ π : Cusp F (Fin 2), IsWeightTwo π → ∃ σ, Const Q.Γ σ ∧ ¬ FactorsThroughDet σ ∧ IsJacquetLanglandsTransfer σ π
def QuaternionMultiplicityOne : Prop := ForAllQuaternionDegreeGtOne fun _ _ _ Q => ∀ σ σ', Const Q.Γ σ → Const Q.Γ σ' → ¬ FactorsThroughDet σ →
  (∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) → σ = σ'
theorem GlobalJacquetLanglands.gj (h : GlobalJacquetLanglands) : QuaternionToGL2Transfer := fun F _ _ Q d => h F Q d
theorem JacquetLanglandsIso.ji (h : JacquetLanglandsIso) : GL2ToQuaternionTransfer := fun F _ _ Q d => h F Q d
end QuaternionJacquetLanglands
end
end
section
open AutomorphicRepresentationsGL (Cusp)
namespace QuaternionJacquetLanglands
def UnitaryCentralCharacter : Prop := ForAllTotallyReal fun F _ _ => ∀ π : Cusp F (Fin 2), IsWeightTwo π → ∀ v α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α → ‖α 0 * α 1‖ = 1
end QuaternionJacquetLanglands
end
section
open scoped Classical
open AutomorphicComparison (Rp)
noncomputable section
namespace QuaternionJacquetLanglands.CorrespondenceIsomorphism
section glue
variable {ι V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
theorem glue {t : ι → Submodule ℂ V} {s : ι → Submodule ℂ V'} (ht : iSupIndep t) (hs : iSupIndep s)
    (e : ∀ a, t a ≃ₗ[ℂ] s a) : ∃ T : V →ₗ[ℂ] V', (∀ a (x : t a), T x = e a x) ∧ (∀ x ∈ ⨆ a, t a, T x = 0 → x = 0) ∧
      (⨆ a, t a).map T = ⨆ a, s a := by
  let c1 := DFinsupp.lsum ℕ (M := fun a => t a) fun a => (t a).subtype
  let c2 := DFinsupp.lsum ℕ (M := fun a => s a) fun a => (s a).subtype
  have i1 : Function.Injective c1 := ht.dfinsupp_lsum_injective
  have i2 : Function.Injective c2 := hs.dfinsupp_lsum_injective
  let E := DFinsupp.mapRange.linearEquiv e
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective c1 (LinearMap.ker_eq_bot.2 i1)
  have hr' : ∀ y, r (c1 y) = y := fun y => LinearMap.congr_fun hr y
  let T : V →ₗ[ℂ] V' := c2 ∘ₗ E.toLinearMap ∘ₗ r
  have hT : ∀ y, T (c1 y) = c2 (E y) := fun y => by simp [T, hr']
  have h1 : ∀ a (x : t a), T x = e a x := fun a x => by
    have e1 : c1 (DFinsupp.single a x) = x := by simp [c1]
    rw [← e1, hT]
    simp [c2, E]
  refine ⟨T, h1, fun x hx h => ?_, ?_⟩
  · rw [Submodule.iSup_eq_range_dfinsupp_lsum] at hx
    obtain ⟨y, rfl⟩ := hx
    have h2 := hT y
    have e2 : E y = 0 := i2 (by rw [map_zero, ← h2]; exact h)
    have : y = 0 := E.injective (by rw [e2, map_zero])
    rw [this, map_zero]
  · rw [Submodule.map_iSup]
    refine iSup_congr fun a => le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [show T x = T ((⟨x, hx⟩ : t a) : V) from rfl, h1]; exact (e a _).2
    · intro y hy
      refine ⟨((e a).symm ⟨y, hy⟩ : t a), ((e a).symm ⟨y, hy⟩).2, ?_⟩
      rw [h1]; simp
end glue
end QuaternionJacquetLanglands.CorrespondenceIsomorphism
end
end
section
open scoped Classical
open Filter NumberField
set_option linter.unusedSectionVars false
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (IsIsomorphicRep Cusp)
noncomputable section
namespace QuaternionJacquetLanglands.CorrespondenceIsomorphism
structure Hy : Prop where
  gj : GlobalJacquetLanglands
  ji : JacquetLanglandsIso
  m1 : QuaternionMultiplicityOne
  hss : HolomorphicFormsSemisimple
  d1 : WeightTwoOfHolomorphic
  d2 : HolomorphicOfWeightTwo
  d3 : HolomorphicConstituents
  ss : FormsAdmissibleSemisimple
  auxCorrespondenceHypothesis : FlG
  smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃
  one : One
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {Q : Quat F}
end QuaternionJacquetLanglands.CorrespondenceIsomorphism
end
end
section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct Quaternion
noncomputable section
namespace QuaternionJacquetLanglands.AdelicQuaternionEmbedding
variable {F : Type} [Field F] [NumberField F] {D : Type} [DivisionRing D] [Algebra F D]
  (e : M.FiniteAdeles F ⊗[F] D ≃ₐ[M.FiniteAdeles F] Matrix (Fin 2) (Fin 2) (M.FiniteAdeles F))
instance nontrivialFiniteAdeles : Nontrivial (M.FiniteAdeles F) := by
  obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
    obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
    exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
  exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
variable (hc : Algebra.IsCentral F D) (hψ : ∀ τ : F →+* ℝ, ∃ ψ : D →+* ℍ[ℝ], ∀ a, ψ (algebraMap F D a) = τ a)
end QuaternionJacquetLanglands.AdelicQuaternionEmbedding
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (LG opR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
structure Hy : Prop where
  key : KeyProposition
  iwahoriBruhat : SimpleTraceFormula.IwahoriBruhatDecomposition
  soft : SimpleTraceFormula.AdelicGroupProperties
  auxHypothesis : FlG
  smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃
  ss : FormsAdmissibleSemisimple
  bnd : QuaternionSatakeParameters
  hss : HolomorphicFormsSemisimple
  d1 : WeightTwoOfHolomorphic
  d2 : HolomorphicOfWeightTwo
  d3 : HolomorphicConstituents
  one : One
  js : RankinSelbergTheory.JacquetShalikaBound₂
  sha : RankinSelbergTheory.Sha
  ucc : UnitaryCentralCharacter
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
structure Env (Q : Quat F) where
  V₁ : Rp (FiniteAdelicGL2 F)
  V₂ : Rp (FiniteAdelicGL2 F)
  j₁ : V₁.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)
  j₂ : V₂.Y →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)
  ε : ℂ
  hε : ‖ε‖ = 1
  n1 : Nice V₁
  n2 : Nice V₂
  i1 : Function.Injective j₁
  r1 : LinearMap.range j₁ = SHa F
  e1 : ∀ g y, j₁ (V₁.π g y) = SymplecticTransfer.rt (iF F g) (j₁ y)
  m2 : Model (FormsOfOpenLevel Q.Γ ℂ) V₂ j₂
  t : TraceIdentityClause V₁ V₂ ε
variable {Q : Quat F}
theorem three {P : Pl F → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∃ u u' v, u ≠ u' ∧ u ≠ v ∧ u' ≠ v ∧ P u ∧ P u' ∧ P v := by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨a, ha⟩ := h.exists
  obtain ⟨b, hb, hab⟩ := (h.and (eventually_cofinite_ne a)).exists
  obtain ⟨c, hc, hca, hcb⟩ := (h.and ((eventually_cofinite_ne a).and (eventually_cofinite_ne b))).exists
  exact ⟨a, b, c, hab.symm, hca.symm, hcb.symm, ha, hb, hc⟩
section sides
variable (E : Env Q)
theorem min_const {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : IsMinimalStableSubspace (MonoidHom.id (FiniteAdelicGL2 F)) σ := h.2
theorem le_r2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : σ ≤ LinearMap.range E.j₂ := by
  rw [E.m2.2.1]; exact h.1
theorem isIrreducibleSubrep_comap_of_constituent {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : IsIrreducibleSubrep E.V₂ (σ.comap E.j₂) :=
  irr_comap (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (le_r2 E h) (min_const h)
theorem const2 {W : Submodule ℂ E.V₂.Y} (h : IsIrreducibleSubrep E.V₂ W) : Const Q.Γ (W.map E.j₂) :=
  ⟨by rw [← E.m2.2.1]; exact LinearMap.map_le_range, irr_map (i := MonoidHom.id _) E.m2.1 E.m2.2.2 h⟩
theorem loc2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : Loc σ w ρ) :
    IsLocalComponentOfSubrep E.V₂ (σ.comap E.j₂) w ρ :=
  localComponent_comap_of_has (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (le_r2 E h) (ι := localToFiniteAdelicGL2 w) (fun _ => rfl) hl.1 hl.2
theorem localComponent_map_of_isLocalComponentOfSubrep {W : Submodule ℂ E.V₂.Y} {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : IsLocalComponentOfSubrep E.V₂ W w ρ) :
    Loc (W.map E.j₂) w ρ :=
  good_and_has_map_of_localComponent (i := MonoidHom.id _) E.m2.1 E.m2.2.2 (ι := localToFiniteAdelicGL2 w) (fun _ => rfl) hl
theorem map_comap2 {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : (σ.comap E.j₂).map E.j₂ = σ := by
  rw [Submodule.map_comap_eq, inf_eq_right.2 (le_r2 E h)]
theorem min_constH {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : IsMinimalStableSubspace (iF F) τ := h.2
theorem le_r1 {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : τ ≤ LinearMap.range E.j₁ := by
  rw [E.r1]; exact h.1
theorem isIrreducibleSubrep_comap_of_holomorphicConstituent {τ : Submodule ℂ (AdelicGL2₂ F → ℂ)} (h : ConstH τ) : IsIrreducibleSubrep E.V₁ (τ.comap E.j₁) :=
  irr_comap E.i1 E.e1 (le_r1 E h) (min_constH h)
theorem constH1 {W : Submodule ℂ E.V₁.Y} (h : IsIrreducibleSubrep E.V₁ W) : ConstH (W.map E.j₁) :=
  ⟨by rw [← E.r1]; exact LinearMap.map_le_range, irr_map E.i1 E.e1 h⟩
end sides
section comps
variable (P : Hy)
include P
theorem loc_uniq {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {w : Pl F} {ρ ρ' : Rp (GLv (Fin 2) w)}
    (a : Loc σ w ρ) (b : Loc σ w ρ') : IsIsomorphicRep ρ ρ' := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  exact ((P.auxHypothesis F τ hg hA).2.1 w ρ ((hl w ρ).1 a)).2.2.1 ρ' ((hl w ρ').1 b)
theorem comps {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) : ∃ ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w),
    (∀ w, Loc σ w (ρ w)) ∧ (∀ w, SymplecticTransfer.Admis (ρ w).π) ∧ ∀ᶠ w in cofinite, (ρ w).Sph := by
  obtain ⟨⟨τ, j, -, hg, hA, -, hl⟩, -⟩ := (P.ss F Q).2.2.2 σ h
  obtain ⟨⟨ρ, h1, h2⟩, h3, -⟩ := P.auxHypothesis F τ hg hA
  exact ⟨ρ, fun w => (hl w _).2 (h1 w), fun w => (h3 w _ (h1 w)).1, h2⟩
theorem exists_model_of_holomorphic_constituent {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) : ∃ (τ : Rp (FiniteAdelicGL2 F)) (j : τ.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)),
    τ.Good ∧ SymplecticTransfer.Admis τ.π ∧ ∀ (w : Pl F) (ρ : Rp (GLv (Fin 2) w)), ρ.Good →
      Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ → IsLocalComponentOfRep τ w ρ := by
  obtain ⟨hc, -⟩ := (P.d3 F).2.1 π ne
  obtain ⟨τ, j, i, r, e, g, a⟩ := (P.hss F).2.2.2.2 _ hc
  refine ⟨τ, j, g, a, fun w ρ hg hh => localComponent_iff_top.2 ?_⟩
  obtain ⟨_, k, k0, -, ke⟩ := localComponent_comap_of_has i e (le_of_eq r.symm) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) hg hh
  exact ⟨hg, k, k0, fun _ => trivial, ke⟩
theorem pi_uniq {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hg : ρ.Good)
    (hh : Has ((iF F).comp (localToFiniteAdelicGL2 w)) (π.1 ⊓ SHa F) ρ) : IsIsomorphicRep ρ (π.loc w) := by
  obtain ⟨τ, j, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  exact ((P.auxHypothesis F τ g a).2.1 w ρ (hl w ρ hg hh)).2.2.1 _ (hl w _ (h2 w).1 (h2 w).2)
theorem pi_comps {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) :
    (∀ w, SymplecticTransfer.Admis (π.loc w).π) ∧ ∀ᶠ w in cofinite, (π.loc w).Sph := by
  obtain ⟨τ, j, g, a, hl⟩ := exists_model_of_holomorphic_constituent P ne
  obtain ⟨-, h2⟩ := (P.d3 F).2.1 π ne
  obtain ⟨⟨ρ, h1, h3⟩, h4, -⟩ := P.auxHypothesis F τ g a
  refine ⟨fun w => (h4 w _ (hl w _ (h2 w).1 (h2 w).2)).1, ?_⟩
  filter_upwards [h3] with w hw
  exact sph_iso hw ((h4 w _ (h1 w)).2.2.1 _ (hl w _ (h2 w).1 (h2 w).2))
theorem to_pi (E : Env Q) {u : Pl F} {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)} {W : Submodule ℂ E.V₁.Y} (h : IsIrreducibleSubrep E.V₁ W)
    (hl : ∀ w ≠ u, IsLocalComponentOfSubrep E.V₁ W w (ρ w)) : ∃ π : Cusp F (Fin 2), IsWeightTwo π ∧ W.map E.j₁ = π.1 ⊓ SHa F ∧ π.1 ⊓ SHa F ≠ ⊥ ∧
      ∀ w ≠ u, IsIsomorphicRep (ρ w) (π.loc w) := by
  have hc := constH1 E h
  obtain ⟨π, e⟩ := (P.d3 F).1 _ hc
  have ne : π.1 ⊓ SHa F ≠ ⊥ := e ▸ hc.2.1
  obtain ⟨φ, hφ, φ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨K, -, hK⟩ := ((P.hss F).2.1 φ).1 hφ.2
  refine ⟨π, P.d1 F π φ (holomorphic_of_mem_holomorphicForms hK) φ0 hφ.1, e, ne, fun w hw => ?_⟩
  obtain ⟨g, hh⟩ := good_and_has_map_of_localComponent E.i1 E.e1 (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w hw)
  exact pi_uniq P ne g (e ▸ hh)
theorem one_place (E : Env Q) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) {ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)}
    (hl : ∀ w, Loc σ w (ρ w)) (hA : ∀ w, SymplecticTransfer.Admis (ρ w).π) (hs : ∀ᶠ w in cofinite, (ρ w).Sph) {u v : Pl F}
    (huv : u ≠ v) (hu : (ρ u).Sph) (hv : (ρ v).Sph) {α : Fin 2 → ℂ} (h1 : AutomorphicRepresentationsGL.HeckeM (ρ v) α)
    (h2 : ‖α 0 * α 1‖ = 1) (h3 : ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v) :
    ∃ π : Cusp F (Fin 2), IsWeightTwo π ∧ π.1 ⊓ SHa F ≠ ⊥ ∧ ∀ w ≠ u, IsIsomorphicRep (ρ w) (π.loc w) := by
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv ρ (fun w _ => ⟨(hl w).1, hA w⟩) hs hv h1 h2 h3
  have pos := cnt_pos c2 (isIrreducibleSubrep_comap_of_constituent E h) (fun w _ => loc2 E h (hl w)) (loc2 E h (hl u)) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨W, hW, hWl⟩ := cnt_get c1 pos
  obtain ⟨π, a, -, b, c⟩ := to_pi P E hW hWl
  exact ⟨π, a, b, c⟩
theorem exists_jacquetLanglandsTransfer (E : Env Q) {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h0 : ¬ FactorsThroughDet σ) : ∃ π, IsJacquetLanglandsTransfer σ π := by
  obtain ⟨ρ, hl, hA, hs⟩ := comps P h
  obtain ⟨u, u', v, huu, huv, hu'v, hu, hu', hv⟩ := three hs
  obtain ⟨α, a1, a2, a3⟩ := P.bnd F Q σ v (ρ v) h h0 (hl v) hv
  obtain ⟨π, w1, n1, i1⟩ := one_place P E h hl hA hs huv hu hv a1 a2 a3
  obtain ⟨π', w2, n2, i2⟩ := one_place P E h hl hA hs hu'v hu' hv a1 a2 a3
  have e : π = π' := P.smo F 2 π π' (by
    filter_upwards [eventually_cofinite_ne u, eventually_cofinite_ne u'] with w b1 b2
    exact representationIso_trans (representationIso_symm (i1 w b1)) (i2 w b2))
  subst e
  refine ⟨π, w1, fun w => ⟨((P.d3 F).2.1 π n1).2 w |>.1, ?_⟩⟩
  by_cases hw : w = u
  · subst hw; exact has_iso (hl w).2 (i2 w huu)
  · exact has_iso (hl w).2 (i1 w hw)
end comps
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (IsIsomorphicRep Fixes Iw Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.HolomorphicFormsSubspace
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
theorem det_localEmbedding_eq_one {w : Pl F} (h : GLv (Fin 2) w) (hd : h.val.det = 1) : (localToFiniteAdelicGL2 w h).val.det = 1 := by
  have e : GeneralLinearGroup.det h = 1 := Units.ext hd
  have d := QuaternionJacquetLanglands.OneDimensionalForms.det_localEmbeddingGL2 w h
  rw [e] at d
  have h2 : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w 1).2 = 1 := congrArg Prod.snd (AutomorphicRepresentationsGL.jIH w).map_one
  rw [h2] at d
  exact congrArg Units.val d
theorem det_one_acts_trivially_of_oneDimensional {σ : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : FactorsThroughDet σ) {w : Pl F} {ρ : Rp (GLv (Fin 2) w)} (hl : Loc σ w ρ)
    {g : GLv (Fin 2) w} (hd : g.val.det = 1) (y : ρ.Y) : ρ.π g y = y := by
  obtain ⟨hg, k, k0, km, ke⟩ := hl
  have hk : LinearMap.ker k = ⊥ := (hg.2.2 (LinearMap.ker k) (fun a ξ hξ => by
    rw [LinearMap.mem_ker, ke, LinearMap.mem_ker.1 hξ]; rfl)).resolve_right fun e => k0 (LinearMap.ker_eq_top.1 e)
  apply LinearMap.ker_eq_bot.1 hk
  rw [ke, h (k y) (km y) _ (det_localEmbedding_eq_one g hd)]
theorem covBy_fin_two : (0 : Fin 2) ⋖ 1 ∧ ¬ (0 : Fin 2) ⋖ 0 ∧ ¬ (1 : Fin 2) ⋖ 0 ∧ ¬ (1 : Fin 2) ⋖ 1 :=
  ⟨⟨by decide, fun c h1 h2 => by revert c; decide⟩, fun h => absurd h.lt (by decide),
    fun h => absurd h.lt (by decide), fun h => absurd h.lt (by decide)⟩
theorem supA_nv (w : Pl F) (x : Fv F w) : SymplecticTransfer.supA (nv w x).val = x := by
  obtain ⟨a, b, c, d⟩ := covBy_fin_two
  simp only [SymplecticTransfer.supA, Fin.sum_univ_two]
  rw [if_neg b, if_pos a, if_neg c, if_neg d]
  simp [nv]
theorem localUnipotent_unitriangular₂ (w : Pl F) (x : Fv F w) : SymplecticTransfer.UniT (nv w x) := fun i j h => by
  fin_cases i <;> fin_cases j <;> simp [nv] at h ⊢
theorem det_nv (w : Pl F) (x : Fv F w) : (nv w x).val.det = 1 := by simp [nv, det_fin_two]
theorem not_triv (hS : RankinSelbergTheory.Sha) (π : Cusp F (Fin 2)) {w : Pl F}
    (ht : ∀ g : GLv (Fin 2) w, g.val.det = 1 → ∀ y, (π.loc w).π g y = y) : False := by
  obtain ⟨ψ, c, n⟩ := exists_psi w
  obtain ⟨-, W, ⟨Λ, hΛ, y, rfl⟩, W0⟩ := hS F 2 π w ψ two_pos c n
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 n
  have : ∃ g, Λ ((π.loc w).π g y) ≠ 0 := by
    by_contra hh; exact W0 (funext fun g => by_contra fun h => hh ⟨g, h⟩)
  obtain ⟨g, hg⟩ := this
  have e := hΛ (nv w x) (localUnipotent_unitriangular₂ w x) ((π.loc w).π g y)
  rw [ht _ (det_nv w x), supA_nv] at e
  have h1 : (ψ x : ℂ) = 1 := by
    have : (1 - (ψ x : ℂ)) * Λ ((π.loc w).π g y) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · linear_combination -h
    · exact absurd h hg
  exact hx (Circle.ext (by simpa using h1))
variable {Q : Quat F} (P : Hy)
include P
theorem not_oneDimensional_of_cuspidal_components {s : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} {π : Cusp F (Fin 2)} {u : Pl F}
    (hL : ∀ w ≠ u, Loc s w (π.loc w)) : ¬ FactorsThroughDet s := fun h => by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨w, hw⟩ := (eventually_cofinite_ne u).exists
  exact not_triv P.sha π fun g hd y => det_one_acts_trivially_of_oneDimensional h (hL w hw) hd y
theorem not_oneDimensional_of_eventually_common_component {σ σ' : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h0 : ¬ FactorsThroughDet σ)
    (hc : ∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) : ¬ FactorsThroughDet σ' := fun h1 => by
  have : Infinite (Pl F) := inferInstance
  obtain ⟨v, ρ, a, b⟩ := hc.exists
  obtain ⟨hg, k, k0, km, ke⟩ := a
  exact k0 (LinearMap.ext fun y => ((P.one F Q).2.2 σ h).2.1 h0 v _ (km y) fun g hd => by
    rw [← ke, det_one_acts_trivially_of_oneDimensional h1 b hd y])
theorem hecke_bound {π : Cusp F (Fin 2)} (hw : IsWeightTwo π) (hs : ∀ᶠ w in cofinite, (π.loc w).Sph)
    (hg : ∀ w, (π.loc w).Good) {v : Pl F} (hv : (π.loc v).Sph) :
    ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc v) α ∧ ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v := by
  have ex : ∀ w, (π.loc w).Sph → ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α := fun w h => RankinSelbergTheory.hecke_ex (hg w) h
  let α' : Pl F → Fin 2 → ℂ := fun w => if h : (π.loc w).Sph then (ex w h).choose else 0
  have hα : ∀ w, (π.loc w).Sph → AutomorphicRepresentationsGL.HeckeM (π.loc w) (α' w) := fun w h => by
    simp only [α', dif_pos h]; exact (ex w h).choose_spec
  let S := (eventually_cofinite.1 hs).toFinset
  have sat : RankinSelbergTheory.Sat π S α' := fun w hw => hα w (by simpa [S] using hw)
  exact ⟨α' v, hα v hv, (P.js F 2 π S α' two_pos hw.1 sat).1 v (by simpa [S] using hv)⟩
theorem exists_jacquetLanglandsTransfer_source_of_isWeightTwo (E : Env Q) {π : Cusp F (Fin 2)} (hw : IsWeightTwo π) : ∃ σ, Const Q.Γ σ ∧ ¬ FactorsThroughDet σ ∧ IsJacquetLanglandsTransfer σ π := by
  have ne := P.d2 F π hw
  obtain ⟨hc, hl⟩ := (P.d3 F).2.1 π ne
  obtain ⟨hA, hs⟩ := pi_comps P ne
  obtain ⟨u, -, v, -, huv, -, hu, -, hv⟩ := three hs
  obtain ⟨α, a1, a3⟩ := hecke_bound P hw hs (fun w => (hl w).1) hv
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv (fun w => π.loc w)
    (fun w _ => ⟨(hl w).1, hA w⟩) hs hv a1 (P.ucc F π hw v α a1) a3
  have l1 : ∀ w, IsLocalComponentOfSubrep E.V₁ ((π.1 ⊓ SHa F).comap E.j₁) w (π.loc w) := fun w =>
    localComponent_comap_of_has E.i1 E.e1 (le_r1 E hc) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w).1 (hl w).2
  have pos := cnt_pos c1 (isIrreducibleSubrep_comap_of_holomorphicConstituent E hc) (fun w _ => l1 w) (l1 u) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨W, hW, hWl⟩ := cnt_get c2 pos
  have hσ : Const Q.Γ (W.map E.j₂) := const2 E hW
  have hL : ∀ w ≠ u, Loc (W.map E.j₂) w (π.loc w) := fun w h => localComponent_map_of_isLocalComponentOfSubrep E (hWl w h)
  have h0 : ¬ FactorsThroughDet (W.map E.j₂) := not_oneDimensional_of_cuspidal_components P hL
  obtain ⟨π', hJ⟩ := exists_jacquetLanglandsTransfer P E hσ h0
  have e : π' = π := P.smo F 2 π' π (by
    filter_upwards [eventually_cofinite_ne u] with w hw
    exact loc_uniq P hσ (hJ.2 w) (hL w hw))
  exact ⟨_, hσ, h0, e ▸ hJ⟩
def dI (π : Cusp F (Fin 2)) (u : Pl F) : ℕ :=
  Module.finrank ℂ (Representation.invariants ((π.loc u).π.comp (Iw u 2).subtype))
theorem count_eq_and_pos_of_spherical (E : Env Q) {π : Cusp F (Fin 2)} (ne : π.1 ⊓ SHa F ≠ ⊥) {u : Pl F} (hu : (π.loc u).Sph) {n : ℕ}
    (c : Cnt E.V₁ u (fun w => π.loc w) n) : n = dI π u ∧ 0 < dI π u := by
  obtain ⟨hc, hl⟩ := (P.d3 F).2.1 π ne
  have l1 : ∀ w, IsLocalComponentOfSubrep E.V₁ ((π.1 ⊓ SHa F).comap E.j₁) w (π.loc w) := fun w =>
    localComponent_comap_of_has E.i1 E.e1 (le_r1 E hc) (ι := (iF F).comp (localToFiniteAdelicGL2 w)) (fun _ => rfl) (hl w).1 (hl w).2
  have pos := cnt_pos c (isIrreducibleSubrep_comap_of_holomorphicConstituent E hc) (fun w _ => l1 w) (l1 u) (fixes_iwahori_of_spherical₂ hu)
  obtain ⟨I, _, τ, a, ind, h1, h2, h3, rfl⟩ := c
  have eqτ : ∀ i, (τ i).map E.j₁ = π.1 ⊓ SHa F := fun i => by
    obtain ⟨π', -, e, -, r⟩ := to_pi P E (h1 i).1 (h1 i).2.1
    have : π' = π := P.smo F 2 π' π (by
      filter_upwards [eventually_cofinite_ne u] with w hw
      exact representationIso_symm (r w hw))
    rw [e, this]
  have ia : ∀ i, IsIsomorphicRep (a i) (π.loc u) := fun i => by
    obtain ⟨g, hh⟩ := good_and_has_map_of_localComponent E.i1 E.e1 (ι := (iF F).comp (localToFiniteAdelicGL2 u)) (fun _ => rfl) (h1 i).2.2.1
    exact pi_uniq P ne g (eqτ i ▸ hh)
  have sub : Subsingleton I := ⟨fun i i' => ind.injective (fun i => (h1 i).1.1)
    (Submodule.map_injective_of_injective E.i1 ((eqτ i).trans (eqτ i').symm))⟩
  have : Nonempty I := by
    by_contra hI
    rw [not_nonempty_iff] at hI
    simp at pos
  obtain ⟨i⟩ := this
  have e := finrank_iso (Iw u 2) (ia i)
  have e2 := Fintype.sum_subsingleton (fun i => Module.finrank ℂ (Representation.invariants ((a i).π.comp (Iw u 2).subtype))) i
  exact ⟨e2.trans e, lt_of_lt_of_eq (h3 i) e⟩
theorem m1_of (E : Env Q) {σ σ' : Submodule ℂ (FiniteAdelicGL2 F → ℂ)} (h : Const Q.Γ σ) (h' : Const Q.Γ σ') (h0 : ¬ FactorsThroughDet σ)
    (hc : ∀ᶠ v in cofinite, ∃ ρ, Loc σ v ρ ∧ Loc σ' v ρ) : σ = σ' := by
  have h0' : ¬ FactorsThroughDet σ' := not_oneDimensional_of_eventually_common_component P h h0 hc
  obtain ⟨π, hJ⟩ := exists_jacquetLanglandsTransfer P E h h0
  obtain ⟨π', hJ'⟩ := exists_jacquetLanglandsTransfer P E h' h0'
  have e : π = π' := P.smo F 2 π π' (by
    filter_upwards [hc] with v hv
    obtain ⟨ρ, a, b⟩ := hv
    exact representationIso_trans (loc_uniq P h (hJ.2 v) a) (loc_uniq P h' b (hJ'.2 v)))
  subst e
  have ne := P.d2 F π hJ.1
  obtain ⟨hA, hs⟩ := pi_comps P ne
  have hl := ((P.d3 F).2.1 π ne).2
  obtain ⟨u, -, v, -, huv, -, hu, -, hv⟩ := three hs
  obtain ⟨α, a1, a3⟩ := hecke_bound P hJ.1 hs (fun w => (hl w).1) hv
  obtain ⟨n, c1, c2⟩ := step P.key P.iwahoriBruhat P.soft E.hε E.n1 E.n2 E.t huv (fun w => π.loc w)
    (fun w _ => ⟨(hl w).1, hA w⟩) hs hv a1 (P.ucc F π hJ.1 v α a1) a3
  obtain ⟨e1, dpos⟩ := count_eq_and_pos_of_spherical P E ne hu c1
  obtain ⟨I, _, τ, a, ind, g1, g2, g3, e2⟩ := c2
  have ia : ∀ i, IsIsomorphicRep (a i) (π.loc u) := fun i => by
    have hσi := const2 E (g1 i).1
    have hL : ∀ w ≠ u, Loc ((τ i).map E.j₂) w (π.loc w) := fun w hw => localComponent_map_of_isLocalComponentOfSubrep E ((g1 i).2.1 w hw)
    obtain ⟨π₂, hJ₂⟩ := exists_jacquetLanglandsTransfer P E hσi (not_oneDimensional_of_cuspidal_components P hL)
    have e3 : π₂ = π := P.smo F 2 π₂ π (by
      filter_upwards [eventually_cofinite_ne u] with w hw
      exact loc_uniq P hσi (hJ₂.2 w) (hL w hw))
    have := loc_uniq P hσi (localComponent_map_of_isLocalComponentOfSubrep E (g1 i).2.2.1) (hJ₂.2 u)
    rwa [e3] at this
  have sum : n = Fintype.card I * dI π u := by
    rw [e2, Finset.sum_congr rfl fun i _ => finrank_iso (Iw u 2) (ia i)]
    simp [dI]
  have cI : Fintype.card I = 1 :=
    Nat.eq_of_mul_eq_mul_right dpos (by rw [← sum, one_mul, e1])
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.1 cI
  have hle : ∀ s : Submodule ℂ (FiniteAdelicGL2 F → ℂ), Const Q.Γ s → (∀ w, Loc s w (π.loc w)) → s.comap E.j₂ = τ i0 := fun s hs hL => by
    have h1 := g2 _ (π.loc u) (isIrreducibleSubrep_comap_of_constituent E hs) (fun w _ => loc2 E hs (hL w)) (loc2 E hs (hL u)) (fixes_iwahori_of_spherical₂ hu)
    have h2 : s.comap E.j₂ ≤ τ i0 := h1.trans (iSup_le fun i => by rw [hi0 i])
    rcases (g1 i0).1.2.2 _ h2 (isIrreducibleSubrep_comap_of_constituent E hs).2.1 with e | e
    · exact absurd e (isIrreducibleSubrep_comap_of_constituent E hs).1
    · exact e
  rw [← map_comap2 E h, ← map_comap2 E h', hle σ h hJ.2, hle σ' h' hJ'.2]
omit P
theorem main (key : KeyProposition) (traceIdentityOnModels_of : TraceIdentityOnModels) (hss : HolomorphicFormsSemisimple) (d1 : WeightTwoOfHolomorphic) (d2 : HolomorphicOfWeightTwo) (d3 : HolomorphicConstituents) (bnd : QuaternionSatakeParameters) (ss : FormsAdmissibleSemisimple) (flg : FlG)
    (one : One) (smo : AutomorphicRepresentationsGL.StrongMultiplicityOne₃) (js : RankinSelbergTheory.JacquetShalikaBound₂) (sha : RankinSelbergTheory.Sha) (ucc : UnitaryCentralCharacter) (iwahoriBruhat : SimpleTraceFormula.IwahoriBruhatDecomposition) (soft : SimpleTraceFormula.AdelicGroupProperties) :
    GlobalJacquetLanglands ∧ JacquetLanglandsIso ∧ QuaternionMultiplicityOne := by
  have P : Hy := ⟨key, iwahoriBruhat, soft, flg, smo, ss, bnd, hss, d1, d2, d3, one, js, sha, ucc⟩
  have env : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (Q : Quat F), 1 < Module.finrank ℚ F →
      Nonempty (Env Q) := fun F _ _ _ Q d => by
    obtain ⟨V₁, V₂, j₁, j₂, ε, a, b, c, d', e, f, g, h⟩ := traceIdentityOnModels_of F d Q
    exact ⟨⟨V₁, V₂, j₁, j₂, ε, a, b, c, d', e, f, g, h⟩⟩
  exact ⟨fun F _ _ _ Q d σ h h0 => let ⟨E⟩ := env F Q d; exists_jacquetLanglandsTransfer P E h h0,
    fun F _ _ _ Q d π hw => let ⟨E⟩ := env F Q d; exists_jacquetLanglandsTransfer_source_of_isWeightTwo P E hw,
    fun F _ _ _ Q d σ σ' h h' h0 hc => let ⟨E⟩ := env F Q d; m1_of P E h h' h0 hc⟩
end QuaternionJacquetLanglands.HolomorphicFormsSubspace
end
end
