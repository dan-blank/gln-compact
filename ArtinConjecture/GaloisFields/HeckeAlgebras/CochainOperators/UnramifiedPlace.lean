import ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.BarResolutions
import ArtinConjecture.GaloisFields.Statements.CocycleOperator.TwoGroups
import ArtinConjecture.GaloisFields.Statements.ZetaCocycle.AnalyticData
import ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.TeichmullerLifts
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeOperator
open ArtinGalois.Z groupCohomology

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem placeEmbedding_val (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) (u : RamanujanSelberg.Pl K) (a b : Fin N) :
    (cpt u (finitePlaceInclusion₂ w h)).val a b = (1 : Matrix (Fin N) (Fin N) (u.adicCompletion K)) a b +
      RestrictedProduct.single (fun x : RamanujanSelberg.Pl K => x.adicCompletionIntegers K) w
        (h.val a b - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion K)) a b) u := by
  show ((RamanujanSelberg.finitePlaceEmbedding w h).val a b).2 u = _
  rw [RamanujanSelberg.HeckeSumCosetOrbit.finiteInclusion_val_apply]
  refine congrArg (· + _) (?_ : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) a b).2 u = _)
  by_cases hab : a = b
  · subst hab; simp only [Matrix.one_apply_eq]; rfl
  · simp only [Matrix.one_apply_ne hab]; rfl

theorem placeComponent_placeEmbedding_self (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) : cpt w (finitePlaceInclusion₂ w h) = h :=
  Units.ext (Matrix.ext fun a b => by rw [placeEmbedding_val, RestrictedProduct.single_eq_same, add_sub_cancel])

theorem placeComponent_placeEmbedding_of_ne {w u : RamanujanSelberg.Pl K} (e : u ≠ w) (h : GL (Fin N) (w.adicCompletion K)) : cpt u (finitePlaceInclusion₂ w h) = 1 :=
  Units.ext (Matrix.ext fun a b => by rw [placeEmbedding_val, RestrictedProduct.single_eq_of_ne _ _ e, add_zero]; rfl)

theorem finiteAdelicGL_ext_placeComponent {g h : FiniteAdelicGeneralLinear₂ K N} (e : ∀ v, cpt v g = cpt v h) : g = h := AutomorphicRepresentationsGL.Loc.gl_ext e

theorem placeEmbedding_mul (w : RamanujanSelberg.Pl K) (x y : GL (Fin N) (w.adicCompletion K)) :
    (finitePlaceInclusion₂ w (x * y) : FiniteAdelicGeneralLinear₂ K N) = finitePlaceInclusion₂ w x * finitePlaceInclusion₂ w y := by
  show GeneralLinearGroup.map _ (RamanujanSelberg.finitePlaceEmbedding w (x * y)) = _
  rw [map_mul]; exact map_mul _ _ _

theorem placeEmbedding_inv (w : RamanujanSelberg.Pl K) (x : GL (Fin N) (w.adicCompletion K)) : (finitePlaceInclusion₂ w x⁻¹ : FiniteAdelicGeneralLinear₂ K N) = (finitePlaceInclusion₂ w x)⁻¹ := by
  show GeneralLinearGroup.map _ (RamanujanSelberg.finitePlaceEmbedding w x⁻¹) = _
  rw [map_inv]; exact map_inv _ _

theorem placeEmbedding_comm_of_component_eq_one (w : RamanujanSelberg.Pl K) (x : GL (Fin N) (w.adicCompletion K)) (g : FiniteAdelicGeneralLinear₂ K N) (hg : cpt w g = 1) :
    g * finitePlaceInclusion₂ w x = finitePlaceInclusion₂ w x * g := finiteAdelicGL_ext_placeComponent fun v => by
  by_cases hv : v = w
  · subst hv; simp [hg]
  · simp [placeComponent_placeEmbedding_of_ne hv]

theorem single_smul {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {e : (K →+* ℂ) → FiniteAdeles₈ K →+* ℂ_[p]}
    (he : ∀ σ, Continuous (e σ) ∧ ∀ x : K, e σ (algebraMap K (FiniteAdeles₈ K) x) = ι (σ x)) (σ : K →+* ℂ) {w : RamanujanSelberg.Pl K}
    (hw : (p : 𝓞 K) ∉ w.asIdeal) (h : GL (Fin N) (w.adicCompletion K)) :
    GeneralLinearGroup.map (e σ) (finitePlaceInclusion₂ w h) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have hs : e σ (ArtinGaloisProofs.LocalIdeleConjugation.sg w 1) = 0 := ArtinGaloisProofs.LocalIdeleConjugation.apply_sg_one_eq_zero_of_notMem (j := ι) he σ hw
  have k : ((finitePlaceInclusion₂ w h).val a b - (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) a b) * (1 - ArtinGaloisProofs.LocalIdeleConjugation.sg w 1) = 0 :=
    AutomorphicRepresentationsGL.ext_ev fun v => by
      by_cases hv : v = w
      · subst hv; simp [ArtinGaloisProofs.LocalIdeleConjugation.eval_finiteAdeleSingle_self]
      · have := congrArg (fun x : GL (Fin N) (v.adicCompletion K) => x.val a b) (placeComponent_placeEmbedding_of_ne hv h)
        rw [map_mul, map_sub, show AutomorphicRepresentationsGL.ev v ((finitePlaceInclusion₂ w h).val a b) = _ from this, map_zero]
        refine mul_eq_zero.2 (Or.inl (sub_eq_zero.2 ?_))
        by_cases hab : a = b
        · subst hab
          exact (Matrix.one_apply_eq _).trans ((map_one (AutomorphicRepresentationsGL.ev v)).symm.trans (congrArg _ (Matrix.one_apply_eq _).symm))
        · exact (Matrix.one_apply_ne hab).trans ((map_zero (AutomorphicRepresentationsGL.ev v)).symm.trans (congrArg _ (Matrix.one_apply_ne hab).symm))
  have := congrArg (e σ) k
  rw [map_mul, map_sub, map_sub, map_one, hs, sub_zero, mul_one, map_zero, sub_eq_zero] at this
  refine this.trans ?_
  by_cases hab : a = b
  · subst hab; simp only [Matrix.one_apply_eq]; exact (map_one _).trans (Matrix.one_apply_eq _).symm
  · simp only [Matrix.one_apply_ne hab]; exact (map_zero _).trans (Matrix.one_apply_ne hab).symm

theorem V_trivial {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {k : (K →+* ℂ) → Fin N → ℤ} {O : Subring ℂ_[p]}
    {δ : Type} [Fintype δ] [DecidableEq δ] {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} (hV : IsLat ι k O V) {w : RamanujanSelberg.Pl K}
    (hw : (p : 𝓞 K) ∉ w.asIdeal) (h : GL (Fin N) (w.adicCompletion K)) :
    V (finitePlaceInclusion₂ w h) = V 1 ∧ ∃ V₀ : Matrix δ δ O, V₀.map O.subtype = V 1 := by
  obtain ⟨-, hint, d, ξ, e, X, Y, -, he, -, -, hf⟩ := hV
  have h1 := hint 1 fun v => by rw [map_one]; exact one_mem _
  refine ⟨?_, Matrix.of fun a b => ⟨V 1 a b, h1 a b⟩, rfl⟩
  have key : ∀ σ, GeneralLinearGroup.map (e σ) (finitePlaceInclusion₂ w h)⁻¹ = GeneralLinearGroup.map (e σ) (1 : FiniteAdelicGeneralLinear₂ K N)⁻¹ := fun σ => by
    rw [map_inv, map_inv, map_one, single_smul he σ hw h]
  simp only [hf, key]

end ArtinGaloisProofs.CochainHeckeOperator
