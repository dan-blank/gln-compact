import Reciprocity.RegularWeight.PadicGroups.SupercuspidalTypes.Supercuspidality
import Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.AddingPlace
import Functoriality.SmallRank.AutomorphicForms.CohomologyU22.SplitPairComponents
open scoped NumberField TensorProduct Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent IsLocalUnitaryEmbedding unitaryProductLevel₂ reindexGL₃)
open ArithmeticGroupCohomology (IsLev Level)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev CuspLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace DegreeUniquenessProof
open UnitaryHarmonicStatements UnitaryBaseChange.UnitaryDescentAscent UnitaryBaseChange.FixedVectorTrace₂ UnitaryTraceFormula UnitaryTraceFormula.FiniteRankTraceDecomposition OrbitalEulerProduct UnitaryTraceFormula.UnitaryOrbitalIntegral
open LocallySymmetricDeRham.LocalVectorLemma (LocalVectorStep exists_level_eigenvector_of_steps cstep exists_finset_fixed_of_split_components)
variable [Rank]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {l : UnitaryWeight E} {u : UnitaryGroupDatum l} {M : Rp (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅)} {w : Pl E} {L' : Level ℂ (UUa E)}
theorem cmp_of (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) :
    unitaryLocalComponent t (u.ef g) = (cp t u.q.x₀)⁻¹ * PP u.q t g * cp t u.q.x₀ := by
  rw [localProjection_eq, u.qe g t]; group
theorem cmp_eq {g g' : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = PP u.q t g') : unitaryLocalComponent t (u.ef g) = unitaryLocalComponent t (u.ef g') := by
  rw [cmp_of, cmp_of, h]
theorem cmp_one {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} {t : Pl E} (h : PP u.q t g = 1) : unitaryLocalComponent t (u.ef g) = 1 := by
  rw [cmp_of, h]; simp
theorem localPart_mem_level {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J) (hw : cP w ≠ w) {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅}
    (hg : u.ef g ∈ L'.K) : u.ef (jj u.q hw (PP u.q w g)) ∈ L'.K := by
  rw [hK] at hg ⊢
  rw [LevelExtensionByPlace.mem_prod] at hg ⊢
  intro t
  by_cases e : t = w
  · subst e
    rw [cmp_eq (PP_jj_self u.q hw _)]; exact hg t
  by_cases e' : t = cP w
  · subst e'
    have : PP u.q (cP w) (jj u.q hw (PP u.q w g)) = PP u.q (cP w) g := by
      rw [PP_conjugate_place_eq_Jm u.q rfl, PP_conjugate_place_eq_Jm u.q rfl g, PP_jj_self]
    rw [cmp_eq this]; exact hg _
  · rw [cmp_one (PP_jj_eq_one_of_ne u.q hw _ e e')]; exact one_mem _
theorem place_structure_level (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J) (hw : cP w ≠ w) :
    InertHeckeOperators.IsLocalProductDecomposition (u.lev L').K ((u.lev L').K.comap (jj u.q hw)) (jj u.q hw) (PP u.q w) where
  pi := PP_jj_self u.q hw
  comm s c hc := (spl u.q hS hw).comm s c hc
  iJ s hs := hs
  pJ g hg := localPart_mem_level hK hw hg
def Tr (u : UnitaryGroupDatum l) (w : Pl E) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) : Prop := PP u.q w g = 1
theorem tr_c {g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅} (h : Tr u w g) : Tr u (cP w) g := by
  show PP u.q (cP w) g = 1
  rw [PP_conjugate_place_eq_Jm u.q rfl, show PP u.q w g = 1 from h, map_one]
theorem tr_step (hw : cP w ≠ w) (g : UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E u.𝔅) (t : Pl E) (h : Tr u t g) :
    Tr u t ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
  have a : Tr u w ((jj u.q hw (PP u.q w g))⁻¹ * g) := by
    show PP u.q w _ = 1
    rw [map_mul, map_inv, PP_jj_self]; simp
  by_cases e : t = w
  · subst e; exact a
  by_cases e' : t = cP w
  · subst e'; exact tr_c a
  · show PP u.q t _ = 1
    rw [map_mul, map_inv, PP_jj_eq_one_of_ne u.q hw _ e e', inv_one, one_mul]; exact h
theorem step_split (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J)
    {N N' : Submodule ℂ M.Y} (hN : IsIrreducibleSubrepresentation M N) (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)}
    (l : IsSplitLocalComponent u.q M N w ρ) (l' : IsSplitLocalComponent u.q M N' w ρ) {z : M.Y} (zN : z ∈ N) (z0 : z ≠ 0) (iz : IsIsotypicVector (u.lev L') M z) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o := (loc_iff u.q M N hw ρ).1 l
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN o
  have P := place_structure_level (u := u) hS hK hw
  obtain ⟨-, -, j, j0, jN, jh⟩ := o
  obtain ⟨u₀, u0, hu⟩ := LocallySymmetricDeRham.InertSplitComponents.locVec P sc hN (j := j) jh j0 jN zN z0
  refine cstep P (prj u.finiteAdelicUnitaryGroupData hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have e := iz ⟨_, hi⟩
  have := hu (MonoidAlgebra.single (PP u.q w g) 1) _ (by
    rw [MonoidAlgebra.mapDomain_single, Representation.asAlgebraHom_single, one_smul]; exact e)
  rwa [Representation.asAlgebraHom_single, one_smul] at this
theorem step_v (hS : SimpleTraceFormula.Soft E (2 * Rank.r)) (hM : IsSmoothAdmissibleUnitarisable M) {J : ∀ w : Pl E, Subgroup (GL (Fin (2 * Rank.r)) (Fv E w))} (hK : L'.K = unitaryProductLevel₂ J)
    {N' : Submodule ℂ M.Y} (hN' : IsIrreducibleSubrepresentation M N') (hw : cP w ≠ w) {ρ : Rp (GLv (Fin (2 * Rank.r)) w)} (l' : IsSplitLocalComponent u.q M N' w ρ)
    (fix : AutomorphicRepresentationsGL.Fixes ρ (PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1)) (h2 : ∀ x ∈ L'.K, unitaryLocalComponent w x ∈ PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1)
    (c1 : ∀ x (hx : x ∈ L'.K), (∀ t, t ≠ w → t ≠ cP w → unitaryLocalComponent t x = 1) → L'.χ ⟨x, hx⟩ = 1) :
    LocalVectorStep (Tr u) M N' (u.lev L') w := by
  have o' := (loc_iff u.q M N' hw ρ).1 l'
  have sc := sch_of_occ (spl u.q hS hw) hM hN' o'
  have P := place_structure_level (u := u) hS hK hw
  obtain ⟨e, e0, he⟩ := fix
  have u0 : ρ.π (cp w u.q.x₀) e ≠ 0 := fun h => e0 (by
    have := congrArg (ρ.π (cp w u.q.x₀)⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul] at this
    simpa using this)
  refine cstep P (prj u.finiteAdelicUnitaryGroupData hM) hN'.2.1 (le_isotypic_top_of_occurs P hN' o') sc u0 (fun g hi => ?_) (fun c h => h) (tr_step hw)
  have m : unitaryLocalComponent w (u.ef (jj u.q hw (PP u.q w g))) ∈ PrincipalCongruenceSubgroup₆ w (2 * Rank.r) 1 := h2 _ hi
  have eb : unitaryLocalComponent w (u.ef (jj u.q hw (PP u.q w g))) = (cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀ := by rw [cmp_of, PP_jj_self]
  have f := he _ m
  rw [eb] at f
  have ch : ((u.lev L').χ ⟨_, hi⟩ : ℂˣ) = 1 := c1 _ hi fun t a b => cmp_one (PP_jj_eq_one_of_ne u.q hw _ a b)
  rw [ch, Units.val_one, one_smul, ← Module.End.mul_apply, ← map_mul,
    show PP u.q w g * cp w u.q.x₀ = cp w u.q.x₀ * ((cp w u.q.x₀)⁻¹ * PP u.q w g * cp w u.q.x₀) by group,
    map_mul, Module.End.mul_apply, f]
end DegreeUniquenessProof
end AutomorphicCohomology
