import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.PureTensors
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Shintani
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.Defs
import Functoriality.SmallRank.LFunctions.Asai.QuadraticBaseChangeSigns
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ComplexConjugate Classical
set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace ArtinSoluble.X.A12.Norm
open AutomorphicRepresentationsGL hiding SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF Cu IsSmoothBoundedCuspidal PartialWhittakerCoefficient pW AeS)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsNondegenerateAdeleCharacter qV IsArchimedeanUnitriangular)
open SymplecticTransfer (UniT supA IntegralGLSubgroup PrincipalCongruenceSubgroupGL)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

open RamanujanSelberg.AdelicModelIsomorphism (e isAdelicModelComparison_productModelEquiv)

theorem exists_central {φ : G K n → ℂ} (h : RamanujanSelberg.Cb φ) : ∃ ω : Hecke K, (∀ z, ‖(ω.χ z : ℂ)‖ = 1) ∧ ∀ z g, φ (scA z * g) = ω.χ z * φ g := by
  choose c hc using h.cen
  obtain ⟨g, ne⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 h.ne
  obtain ⟨B, hB⟩ := h.bdd
  obtain ⟨f, hf⟩ : ∃ f : IdeleGroup₃ K →* ℂ, ∀ z g, φ (scA z * g) = f z * φ g :=
    ⟨⟨⟨c, mul_right_cancel₀ ne (by rw [← hc, adelicScalar_one, one_mul, one_mul])⟩, fun a b => mul_right_cancel₀ ne (by
      dsimp only; rw [← hc, adelicScalar_mul, mul_assoc, hc, hc, mul_assoc])⟩, hc⟩
  have eq (z) : φ (scA z * g) / φ g = f z := by rw [hf, mul_div_cancel_right₀ _ ne]
  have cf : Continuous f := ((h.cont.comp (continuous_adelicScalar.mul continuous_const)).div_const _).congr eq
  have le (z) : ‖f z‖ ≤ 1 := not_lt.1 fun l => by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B / ‖φ g‖) l
    rw [← norm_pow, ← map_pow, ← eq, norm_div] at hm
    exact hm.not_ge (div_le_div_of_nonneg_right (hB _) (norm_nonneg _))
  refine ⟨⟨f.toHomUnits, Units.continuous_iff.2 ⟨cf, cf.comp continuous_inv⟩, fun a => Units.ext ?_⟩, fun z => (le z).antisymm ?_, hf⟩
  · rw [MonoidHom.coe_toHomUnits, ← eq, adelicScalar_principalIdele, h.inv, div_self ne, Units.val_one]
  · have := mul_le_of_le_one_right (norm_nonneg (f z)) (le z⁻¹)
    rwa [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one] at this

theorem exists_scalar_eq_localEmbedding (v : RankinSelbergTheory.Pl K) (t) : ∃ s : GLv (Fin n) v, (scA (localIdeleEmbedding₂ v t) : G K n) = finitePlaceEmbeddingGL v s := by
  refine ⟨cp v (scA (localIdeleEmbedding₂ v t) : G K n).2, Prod.ext (Prod.ext (funext fun _ => map_one (GeneralLinearGroup.scalar (Fin n)))
    (funext fun _ => map_one (GeneralLinearGroup.scalar (Fin n)))) (AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_)⟩
  rcases eq_or_ne u v with rfl | ne
  · rw [cp_jF_snd]
  rw [localComponent_finiteEmbedding_of_ne₂ ne]
  refine Units.ext ?_
  show (diagonal fun _ : Fin n => upd v 1 t.val).map (ev u) = 1
  rw [diagonal_map (map_zero _), ev_update_ne ne, map_one, diagonal_one]

theorem isCasselmanShalika_unique {v : RankinSelbergTheory.Pl K} {ψ α} {W W' : GLv (Fin n) v → ℂ} (h : SymplecticTransfer.IsCasselmanShalika ψ α W) (h' : SymplecticTransfer.IsCasselmanShalika ψ α W') : W = W' := funext fun g => by
  obtain ⟨u, μ, k, a, b, rfl⟩ := SymplecticTransfer.iwasawa_GL g
  rw [h u μ k a b, h' u μ k a b]

theorem unram_of_unr {Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix K n} {S} (h : Z.Unr S) {v} (m : v ∉ S) : SymplecticTransfer.Unram v (Z.ψl v) := by
  refine ⟨fun x hx => (h v m 0).2 le_rfl x (by rwa [zpow_zero]), ?_⟩
  by_contra! c
  exact absurd ((h v m 1).1 fun y hy => c y (by rwa [zpow_one] at hy)) (by norm_num)

variable {k : DworkFamily.St.Fld} [NumberField k]

theorem exists_common_central [NeZero n] {χ} {φ φ' : G k n → ℂ} {w w' W W'} (h : RamanujanSelberg.Cb φ) (h' : RamanujanSelberg.Cb φ') (p : Pure χ φ w W) (p' : Pure χ φ' w' W')
    (eq : ∀ᶠ v in cofinite, W v = W' v) :
    ∃ ω : ℝ → Circle, (∀ τ g, φ (scA (aI τ) * g) = ω τ * φ g) ∧ ∀ τ g, φ' (scA (aI τ) * g) = ω τ * φ' g := by
  obtain ⟨ω, un, c⟩ := exists_central h
  obtain ⟨ω', -, c'⟩ := exists_central h'
  obtain rfl : ω = ω' := LocalCoefficients.BaseChangeRankOne.strong_multiplicity_one_heckeChar (by
    filter_upwards [eq, p.ae] with v eq one
    refine MonoidHom.ext fun t => Units.ext ?_
    obtain ⟨s, hs⟩ := exists_scalar_eq_localEmbedding (n := n) v t
    have a := p.rel (s := {s}) (t := id) (l := ω.χ (localIdeleEmbedding₂ v t)) (fun g => by rw [Finset.sum_singleton, id, ← hs, ← AutomorphicRepresentationsGL.adelicScalar_comm, c]) 1
    have b := p'.rel (s := {s}) (t := id) (l := ω'.χ (localIdeleEmbedding₂ v t)) (fun g => by rw [Finset.sum_singleton, id, ← hs, ← AutomorphicRepresentationsGL.adelicScalar_comm, c']) 1
    rw [← eq, a, one.1, mul_one, mul_one] at b
    rwa [Hecke.loc_apply, Hecke.loc_apply])
  exact ⟨fun τ => ⟨ω.χ (aI τ), mem_sphere_zero_iff_norm.2 (un _)⟩, fun _ => c _, fun _ => c' _⟩

variable [IsCMField k]

theorem ab_eq (x : RamanujanSelberg.G k n) : ArtinGalois.SliceCentralCharacter.ab x = RankinSelbergTheory.ad (e x) := by
  have : IsEmpty (AutomorphicRepresentationsGL.RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  rw [ArtinGalois.SliceCentralCharacter.ab, RankinSelbergTheory.ad, abI, Finset.univ_eq_empty (α := AutomorphicRepresentationsGL.RP k), Finset.prod_empty, one_mul, mul_comm]
  refine congrArg₂ (· * ·) (Fintype.prod_equiv (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex).symm _ _ fun w => rfl) (finprod_congr fun v => ?_)
  exact congrArg (fun y : Fv k v => ‖y‖) ((ev v).map_det (e x).2.val).symm

end ArtinSoluble.X.A12.Norm
