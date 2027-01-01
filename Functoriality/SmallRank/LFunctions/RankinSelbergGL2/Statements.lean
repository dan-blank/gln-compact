import Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
section
open NumberField Matrix MeasureTheory Filter Topology Set Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open AutomorphicRepresentationsGL
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter psi)
variable {K : Type} [Field K] [NumberField K]
def bt2 (v : Pl K) (b : ℂ) (u₁ u₂ : ℂ) : Fin 2 → ℂ := ![b * (SymplecticTransfer.qv v : ℂ) ^ (-u₁), b * (SymplecticTransfer.qv v : ℂ) ^ (-u₂)]
def sig (χ : Cusp K (Fin 1)) (u : Fin 2 → ℂ) (v : Pl K) (i : Fin (borel 2).r) : Rp (GLv ((borel 2).B i) v) :=
  reidx (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) ((χ.loc v).tw (u i))
def Ich (χ : Cusp K (Fin 1)) (u₁ u₂ : ℂ) (v : Pl K) : Rp (GLv (Fin 2) v) := parabolicProduct (borel 2) (sig χ ![u₁, u₂] v)
end RankinSelbergTheory.GlobalIntegralRelations
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL RankinSelbergTheory.GlobalIntegralRelations
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
def EisensteinWithArchWhittaker : Prop := ∀ (K : Type) [Field K] [NumberField K] (χ : Cusp K (Fin 1)) (e : ℕ) (u₁ u₂ : ℂ) (w : ArchimedeanGL₃ K 2 → ℂ),
  χ.Unitary → SgnInf χ (fun _ => e) → |(u₁ - u₂).re| < 1 → IsArchWhittakerOfType e u₁ u₂ w →
  ∃ (φ' : G K 2 → ℂ) (W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ), Au φ' ∧ (∃ r B, HasModerateGrowth₃ r B φ') ∧
    (∃ z : ℂ, ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) ∧
    PartialWhittakerCoefficient (χb K false) 1 φ' = pW w W' ∧
    (∀ v, W' v ∈ Wh (Ich χ u₁ u₂ v) (psi v)⁻¹ ∧ W' v 1 = 1 ∧ Continuous (W' v) ∧
      ∀ u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) ∧
    ∀ β : Pl K → Fin 1 → ℂ, (∀ᶠ v in cofinite, HeckeM (χ.loc v) (β v)) →
      ∀ᶠ v in cofinite, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (β v 0) u₁ u₂) (W' v)
end RankinSelbergTheory
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
noncomputable section
namespace RankinSelbergTheory.EisensteinWhittakerGL2
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv)
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K]
def evU (v : Pl K) (u : (FiniteAdeles₄ K)ˣ) : (Fv K v)ˣ := Units.map (ev v).toMonoidHom u
def LocChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (h : Hecke K) (v : Pl K),
  (∀ (g : GLv (Fin 1) v) y, (h.cusp.loc v).π g y = (h.loc v (GeneralLinearGroup.det g) : ℂ) • y) ∧
  Nonempty ((h.cusp.loc v).Y ≃ₗ[ℂ] ℂ) ∧ IsOpen {x : (Fv K v)ˣ | h.loc v x = 1}
def SphChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (h : Hecke K) (v : Pl K) (β : Fin 1 → ℂ),
  HeckeM (h.cusp.loc v) β → (∀ x : (Fv K v)ˣ, ‖x.val‖ = 1 → h.loc v x = 1) ∧ (h.loc v (SymplecticTransfer.unif v) : ℂ) = β 0
end RankinSelbergTheory.EisensteinWhittakerGL2
end
end
section
open NumberField Matrix Filter Topology Finset
open scoped Classical
noncomputable section
namespace RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Fv Pl)
open SymplecticTransfer (qv residueCard_pos₃ unif)
variable {K : Type} [Field K] [NumberField K]
theorem psf_finset_sum_eq_prod (S : Finset (Pl K)) (f : ∀ v : Pl K, FiniteAdeles₄ K) :
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (∑ v ∈ S, f v) = ∏ v ∈ S, LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (f v) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]
theorem finiteAdeleAddChar_eq_finprod (x : FiniteAdeles₄ K) : (Function.mulSupport fun v : Pl K => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (ev v x)).Finite ∧
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar x = ∏ᶠ v, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (ev v x) := by
  set S := (eventually_cofinite.1 (ev_int x)).toFinset with hS
  have sup : (Function.mulSupport fun v : Pl K => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi v (ev v x)) ⊆ S := fun v hv => by
    by_contra m
    exact hv (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_triv v _ (by simpa [S] using m))
  refine ⟨S.finite_toSet.subset sup, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ sup]
  have e : x = ∑ v ∈ S, upd v 0 (ev v x) + (x - ∑ v ∈ S, upd v 0 (ev v x)) := by ring
  have o : ∀ w, ‖ev w (x - ∑ v ∈ S, upd v 0 (ev v x))‖ ≤ 1 := fun w => by
    rw [map_sub, map_sum]
    by_cases hw : w ∈ S
    · rw [Finset.sum_eq_single w (fun v _ hv => by rw [ev_update_ne hv.symm]; simp) (by simp [hw]), ev_update_self]; simp
    · have : ‖ev w x‖ ≤ 1 := by simpa [S] using hw
      rw [Finset.sum_eq_zero (fun v hv => by rw [ev_update_ne (by rintro rfl; exact hw hv)]; simp), sub_zero]
      exact this
  have p0 : LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (x - ∑ v ∈ S, upd v 0 (ev v x)) = 1 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleCharacter_eq_of_norm_sub_le (q := 0) (fun v => by
    rw [map_zero, zero_sub, norm_neg]; exact o v)).trans (by simp)
  have p1 : LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar x = LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdeleAddChar (∑ v ∈ S, upd v 0 (ev v x) + (x - ∑ v ∈ S, upd v 0 (ev v x))) := congrArg _ e
  rw [p1, AddChar.map_add_eq_mul, p0, mul_one, psf_finset_sum_eq_prod]
  simp only [LocalHarmonicAnalysis.StrongMultiplicityOne₂.finiteAdelicChar_update]
end RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical RestrictedProduct
noncomputable section
namespace RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AutomorphicRepresentationsGL RankinSelbergTheory.EisensteinWhittakerGL2
open AdelicSymplecticBasics (Fv Pl)
variable {K : Type} [Field K] [NumberField K]
def sM : ((v : Pl K) → v.adicCompletionIntegers K) → FiniteAdeles₄ K :=
  RestrictedProduct.structureMap (fun v : Pl K => Fv K v) (fun v => v.adicCompletionIntegers K) cofinite
theorem continuous_scalarMatrix : Continuous (sM (K := K)) :=
  (RestrictedProduct.isEmbedding_structureMap (R := fun v : Pl K => Fv K v)
    (A := fun v => v.adicCompletionIntegers K) (𝓕 := cofinite)).continuous
theorem exists_finset_mem_open_of_ev_eq_one {V : Set (FiniteAdeles₄ K)} (hV : IsOpen V) (h1 : (1 : FiniteAdeles₄ K) ∈ V) :
    ∃ S : Finset (Pl K), ∀ a ∈ IntegralFiniteAdeles₃ K, (∀ v ∈ S, ev v a = 1) → a ∈ V := by
  have o : IsOpen (sM ⁻¹' V) := hV.preimage continuous_scalarMatrix
  have e1 : (fun _ => 1 : (v : Pl K) → v.adicCompletionIntegers K) ∈ sM ⁻¹' V := by
    show sM _ ∈ V
    rwa [show sM (fun _ => 1 : (v : Pl K) → v.adicCompletionIntegers K) = 1 from ext_ev fun v => by simp; rfl]
  obtain ⟨S, u, hu, hs⟩ := isOpen_pi_iff.1 o _ e1
  refine ⟨S, fun a ha e => ?_⟩
  let b : (v : Pl K) → v.adicCompletionIntegers K := fun v => ⟨ev v a, (SymplecticTransfer.mem_int_iff _).2 (ha v)⟩
  have eb : sM b = a := ext_ev fun v => rfl
  rw [← eb]
  refine hs fun v hv => ?_
  have : b v = 1 := Subtype.ext (e v hv)
  rw [this]; exact (hu v hv).2
theorem near1U {U : Set (FiniteAdeles₄ K)ˣ} (hU : IsOpen U) (h1 : (1 : (FiniteAdeles₄ K)ˣ) ∈ U) :
    ∃ S : Finset (Pl K), ∀ u ∈ IntegralFiniteAdeleUnits K, (∀ v ∈ S, ev v u.val = 1) → u ∈ U := by
  obtain ⟨Z, hZ, rfl⟩ := Units.isEmbedding_embedProduct.isInducing.isOpen_iff.1 hU
  obtain ⟨V₁, V₂, o₁, o₂, m₁, m₂, hs⟩ := isOpen_prod_iff.1 hZ 1 (MulOpposite.op 1) (by simpa using h1)
  obtain ⟨S₁, h₁⟩ := exists_finset_mem_open_of_ev_eq_one o₁ m₁
  obtain ⟨S₂, h₂⟩ := exists_finset_mem_open_of_ev_eq_one (o₂.preimage MulOpposite.continuous_op) m₂
  refine ⟨S₁ ∪ S₂, fun u hu e => hs ⟨h₁ _ hu.1 fun v hv => e v (Finset.mem_union_left _ hv), h₂ _ hu.2 fun v hv => ?_⟩⟩
  have := e v (Finset.mem_union_right _ hv)
  have m : ev v u.val * ev v (u⁻¹).val = 1 := by rw [← map_mul]; simp
  rwa [this, one_mul] at m
def IntegralUnitsTrivialAt (S : Finset (Pl K)) : Subgroup (FiniteAdeles₄ K)ˣ where
  carrier := {u | u ∈ IntegralFiniteAdeleUnits K ∧ ∀ v ∈ S, ev v u.val = 1}
  mul_mem' ha hb := ⟨mul_mem ha.1 hb.1, fun v hv => by simp [ha.2 v hv, hb.2 v hv]⟩
  one_mem' := ⟨one_mem _, fun v _ => by simp⟩
  inv_mem' {u} ha := ⟨inv_mem ha.1, fun v hv => by
    have m : ev v u.val * ev v (u⁻¹).val = 1 := by rw [← map_mul]; simp
    rwa [ha.2 v hv, one_mul] at m⟩
theorem ker_S (c : (FiniteAdeles₄ K)ˣ →* ℂˣ) (hc : Continuous c) : ∃ S : Finset (Pl K), ∀ u ∈ IntegralUnitsTrivialAt S, c u = 1 := by
  have cc : Continuous fun u => (c u : ℂ) := Units.continuous_val.comp hc
  obtain ⟨S, hS⟩ := near1U (U := {u | ‖(c u : ℂ) - 1‖ < 1}) (isOpen_lt (by fun_prop) continuous_const) (by simp)
  refine ⟨S, ?_⟩
  have hD : ∀ u ∈ IntegralUnitsTrivialAt S, ‖(c u : ℂ) - 1‖ < 1 := fun u hu => hS u hu.1 hu.2
  have b : ∀ u ∈ IntegralUnitsTrivialAt S, ‖(c u : ℂ)‖ ≤ 1 := fun u hu => by
    by_contra! h
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt h).eventually_gt_atTop 2).exists
    have h1 : ‖(c (u ^ k) : ℂ) - 1‖ < 1 := hD _ (pow_mem hu k)
    have h2 := norm_add_le ((c (u ^ k) : ℂ) - 1) 1
    simp at h1 h2; linarith
  intro u hu
  have i := b _ (inv_mem hu)
  have n0 : 0 < ‖(c u : ℂ)‖ := norm_pos_iff.2 (Units.ne_zero _)
  rw [map_inv, Units.val_inv_eq_inv_val, norm_inv] at i
  have i' : 1 ≤ ‖(c u : ℂ)‖ := (inv_le_one₀ n0).1 i
  exact Units.ext (AdelicSymplecticBasics.no_small (le_antisymm (b u hu) i') fun k => by simpa using hD _ (pow_mem hu k))
def evH (v : Pl K) : (FiniteAdeles₄ K)ˣ →* (Fv K v)ˣ := Units.map (ev v).toMonoidHom
theorem unitComponent_val (v : Pl K) (u : (FiniteAdeles₄ K)ˣ) : (evH v u).val = ev v u.val := rfl
def localToFiniteIdele (v : Pl K) (x : (Fv K v)ˣ) : (FiniteAdeles₄ K)ˣ := (localIdeleEmbedding₂ v x).2
theorem unitComponent_localInclusion (v : Pl K) (x) : evH v (localToFiniteIdele v x) = x := Units.ext (ev_update_self v 1 x.val)
theorem unitComponent_localInclusion_of_ne {v w : Pl K} (h : w ≠ v) (x) : evH w (localToFiniteIdele v x) = 1 := Units.ext ((ev_update_ne h 1 x.val).trans (by simp))
theorem finChar1 (h : Hecke K) (u : (FiniteAdeles₄ K)ˣ) :
    (Function.mulSupport fun v : Pl K => (h.loc v (evU v u) : ℂ)).Finite ∧ (h.χ (1, u) : ℂ) = ∏ᶠ v, (h.loc v (evU v u) : ℂ) := by
  let c : (FiniteAdeles₄ K)ˣ →* ℂˣ := h.χ.comp (MonoidHom.inr _ _)
  have hc : Continuous c := h.cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨S, hS⟩ := ker_S c hc
  have uc : ∀ v x, c (localToFiniteIdele v x) = h.loc v x := fun v x => by rw [h.loc_apply]; rfl
  have fin := Filter.eventually_cofinite.1 ((ev_int u.val).and (ev_int (u⁻¹).val))
  let T : Finset (Pl K) := S ∪ (Set.Finite.toFinset fin)
  have hT : ∀ v ∉ T, ‖(evH v u).val‖ = 1 := fun v hv => by
    have : v ∉ (Set.Finite.toFinset fin) := fun m => hv (Finset.mem_union_right _ m)
    simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at this
    exact nrm_one this.1 this.2
  have vS : ∀ v ∉ T, v ∉ S := fun v hv m => hv (Finset.mem_union_left _ m)
  have ones : ∀ v ∉ T, h.loc v (evU v u) = 1 := fun v hv => by
    rw [← uc]
    refine hS _ ⟨mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun w hw => ?_⟩
    · by_cases e : w = v
      · subst e; rw [← unitComponent_val, show evU w u = evH w u from rfl, unitComponent_localInclusion]; exact hT w hv
      · rw [← unitComponent_val, show evU v u = evH v u from rfl, unitComponent_localInclusion_of_ne e]; simp
    · have e : w ≠ v := fun e => vS v hv (e ▸ hw)
      rw [← unitComponent_val, unitComponent_localInclusion_of_ne e]; rfl
  have sup : (Function.mulSupport fun v : Pl K => (h.loc v (evU v u) : ℂ)) ⊆ T := fun v hv => by
    by_contra m
    exact hv (by simp [ones v m])
  refine ⟨T.finite_toSet.subset sup, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ sup]
  set P : (FiniteAdeles₄ K)ˣ := ∏ v ∈ T, localToFiniteIdele v (evH v u) with hP
  have eP : ∀ w, evH w P = ∏ v ∈ T, evH w (localToFiniteIdele v (evH v u)) := fun w => map_prod _ _ _
  have in1 : ∀ w ∈ T, evH w (u * P⁻¹) = 1 := fun w hw => by
    rw [map_mul, map_inv, eP, Finset.prod_eq_single_of_mem w hw fun v _ e => unitComponent_localInclusion_of_ne e.symm _, unitComponent_localInclusion, mul_inv_cancel]
  have out : ∀ w ∉ T, evH w (u * P⁻¹) = evH w u := fun w hw => by
    rw [map_mul, map_inv, eP, Finset.prod_eq_one fun v hv => unitComponent_localInclusion_of_ne (by rintro rfl; exact hw hv) _, inv_one, mul_one]
  have k : c (u * P⁻¹) = 1 := hS _ ⟨mem_integralFiniteAdeleUnits_iff.2 fun w => ?_, fun w hw => ?_⟩
  · have e : c u = c P := by simpa [mul_inv_eq_one] using k
    have e2 : (h.χ (1, u) : ℂ) = c u := rfl
    rw [e2, e, hP, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun v _ => by rw [uc]; rfl
  · by_cases m : w ∈ T
    · rw [← unitComponent_val, in1 w m]; simp
    · rw [← unitComponent_val, out w m]; exact hT w m
  · rw [← unitComponent_val, in1 w (Finset.mem_union_left _ hw)]; rfl
end RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
end
end
section
open NumberField Matrix Filter Topology
noncomputable section
namespace RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
open AutomorphicRepresentationsGL RankinSelbergTheory.EisensteinWhittakerGL2
open AdelicSymplecticBasics (Fv Pl)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K]
theorem loc_pi (h : Hecke K) (v : Pl K) :
    (∀ (g : GLv (Fin 1) v) y, (h.cusp.loc v).π g y = (h.loc v (GeneralLinearGroup.det g) : ℂ) • y) ∧
    Nonempty ((h.cusp.loc v).Y ≃ₗ[ℂ] ℂ) := by
  obtain ⟨e, he⟩ := (RankinSelbergTheory.WhittakerModels.loc_spec h.cusp v).2.2 _ (h.isLoc v)
  refine ⟨fun g y => ?_, ⟨e.symm⟩⟩
  obtain ⟨y0, rfl⟩ := e.surjective y
  rw [← he]
  exact map_smul e _ y0
theorem sc_apply {R : Type} [CommRing R] (x : Rˣ) (i j : Fin 1) :
    (GeneralLinearGroup.scalar (Fin 1) x).val i j = x.val := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [GeneralLinearGroup.scalar]
theorem sc_det {R : Type} [CommRing R] (x : Rˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) x) = x :=
  Units.ext (by simp [Matrix.det_fin_one, sc_apply])
theorem sc_cont (v : Pl K) : Continuous (GeneralLinearGroup.scalar (Fin 1) : (Fv K v)ˣ → GLv (Fin 1) v) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_⟩
  · simpa [sc_apply] using (Units.continuous_val : Continuous fun x : (Fv K v)ˣ => x.val)
  · have : ∀ x : (Fv K v)ˣ, (↑(GeneralLinearGroup.scalar (Fin 1) x)⁻¹ : Matrix (Fin 1) (Fin 1) (Fv K v)) i j = (x⁻¹).val := fun x => by
      rw [← map_inv, sc_apply]
    simpa [this] using (Units.continuous_coe_inv : Continuous fun x : (Fv K v)ˣ => (x⁻¹ : (Fv K v)ˣ).val)
theorem loc_open (h : Hecke K) (v : Pl K) : IsOpen {x : (Fv K v)ˣ | h.loc v x = 1} := by
  let c : GLv (Fin 1) v →* ℂˣ := (h.loc v).comp GeneralLinearGroup.det
  have hc : Continuous c := (h.loc_cont v).comp AutomorphicRepresentationsGL.det_cont
  have e1 := Loc.char_open c hc
  have e2 : ∀ᶠ x : (Fv K v)ˣ in 𝓝 1, (c (GeneralLinearGroup.scalar (Fin 1) x) : ℂ) = 1 :=
    ((sc_cont v).tendsto 1).eventually (by rw [map_one]; exact e1)
  exact Subgroup.isOpen_of_mem_nhds (h.loc v).ker (e2.mono fun x hx => Units.ext (by simpa [c, sc_det] using hx))
theorem locChar : LocChar := fun K _ _ h v => ⟨(loc_pi h v).1, (loc_pi h v).2, loc_open h v⟩
theorem borel_one_rho_eq_zero₂ (i : Fin 1) : (AutomorphicRepresentationsGL.borel 1).rho i = 0 := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  show ((((Finset.univ : Finset (Fin 1)).filter fun a => (0 : Fin 1) < a).card : ℂ) -
    ((Finset.univ.filter fun a : Fin 1 => a < (0 : Fin 1)).card : ℂ)) / 2 = 0
  simp
theorem sph_unr (h : Hecke K) (v : Pl K) (hs : (h.cusp.loc v).Sph) (x : (Fv K v)ˣ) (hx : ‖x.val‖ = 1) : h.loc v x = 1 := by
  obtain ⟨y, y0, hy⟩ := hs
  have k : GeneralLinearGroup.scalar (Fin 1) x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 1) :=
    SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => by rw [sc_apply]; exact hx.le, by simp [Matrix.det_fin_one, sc_apply, hx]⟩
  have e := hy _ k
  rw [(loc_pi h v).1, sc_det] at e
  have : ((h.loc v x : ℂ) - 1) • y = 0 := by rw [sub_smul, one_smul, e, sub_self]
  exact Units.ext (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right y0))
theorem sph_val (h : Hecke K) (v : Pl K) (z : Fin 1 → ℂ)
    (hq : AutomorphicComparison.IsSubquotientRep (AutomorphicComparison.ParabolicInducedSpace (AutomorphicRepresentationsGL.borel 1) (fun _ => triv _) z) (h.cusp.loc v)) :
    (h.loc v (SymplecticTransfer.unif v) : ℂ) = (SymplecticTransfer.qv v : ℂ) ^ (-z 0) := by
  obtain ⟨hp, ⟨e⟩⟩ := loc_pi h v
  obtain ⟨A, hA, -, T, hT, ht⟩ := hq
  have y0 : e.symm 1 ≠ 0 := by simp
  have ym : e.symm 1 ∈ A.map T := hT ▸ Submodule.mem_top
  obtain ⟨f, fA, fy⟩ := ym
  have hf := AutomorphicComparison.mem_parabolicInducedSpace.1 (hA fA)
  set g : GLv (Fin 1) v := GeneralLinearGroup.scalar (Fin 1) (SymplecticTransfer.unif v) with hg
  obtain ⟨l, hl⟩ := (AutomorphicRepresentationsGL.borel 1).exists_hasLeviComponent (p := g) (A := Fv K v) fun a b c => absurd c (by
    rw [Subsingleton.elim a b]; exact lt_irrefl _)
  let i0 : Fin (AutomorphicRepresentationsGL.borel 1).r := (0 : Fin 1)
  have d : (l i0).val.det = (SymplecticTransfer.unif v).val := by
    have := hl.det
    rw [show (Finset.univ : Finset (Fin (AutomorphicRepresentationsGL.borel 1).r)) = {i0} from rfl, Finset.prod_singleton] at this
    rw [← this, hg]; simp [Matrix.det_fin_one, sc_apply]
  set C : ℂ := ∏ i, (((‖(l i).val.det‖ : ℝ)) : ℂ) ^ (z i + (AutomorphicRepresentationsGL.borel 1).rho i) with hC
  have C1 : C = (SymplecticTransfer.qv v : ℂ) ^ (-z 0) := by
    have c0 : C = (((‖(l i0).val.det‖ : ℝ)) : ℂ) ^ (z 0 + (AutomorphicRepresentationsGL.borel 1).rho i0) :=
      Finset.prod_singleton (fun i : Fin (AutomorphicRepresentationsGL.borel 1).r => (((‖(l i).val.det‖ : ℝ)) : ℂ) ^ (z i + (AutomorphicRepresentationsGL.borel 1).rho i)) i0
    rw [c0, show (AutomorphicRepresentationsGL.borel 1).rho i0 = 0 from borel_one_rho_eq_zero₂ 0, add_zero, d,
      SymplecticTransfer.norm_unif, Complex.ofReal_inv, Complex.inv_cpow _ _ (by
        rw [Complex.arg_ofReal_of_nonneg (SymplecticTransfer.residueCard_pos₃ v).le]; exact Real.pi_pos.ne), Complex.cpow_neg]
  have rtf : SymplecticTransfer.rt g f = C • f := funext fun x => by
    have cm : x * g = g * x := Units.ext (Matrix.ext fun i j => by
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp [Matrix.mul_apply, mul_comm])
    show f (x * g) = C • f x
    rw [cm, hf.2 l g x hl]
    beta_reduce
    have : (fun i => (triv (GLv ((AutomorphicRepresentationsGL.borel 1).B i) v)).π (l i)) = fun i => LinearMap.id := rfl
    rw [this, PiTensorProduct.map_id]; rfl
  have e2 := ht g f fA
  rw [rtf, map_smul, fy, hp, hg, sc_det] at e2
  have : (C - (h.loc v (SymplecticTransfer.unif v) : ℂ)) • e.symm 1 = 0 := by rw [sub_smul, e2, sub_self]
  rw [← C1]
  exact (sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right y0)).symm
theorem sphChar : SphChar := fun K _ _ h v β hb => by
  obtain ⟨hs, z, hq, hz⟩ := hb
  exact ⟨sph_unr h v hs, by rw [hz]; exact sph_val h v z hq⟩
end RankinSelbergTheory.UnramifiedPrincipalSeriesFamily
end
end
