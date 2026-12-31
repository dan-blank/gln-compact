import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.ApproximateIdentities
import ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.Eigenfunctions
import ArtinConjecture.GaloisFields.Statements.ConverseTheorem.HeckeCalculus
open NumberField MeasureTheory ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinSoluble.X.A12
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.Fr.CalcR
theorem inner_eq {X : Type} [MeasurableSpace X] {μ : Measure X} {a b : Lp ℂ 2 μ} {f g : X → ℂ} (ha : a =ᵐ[μ] f) (hb : b =ᵐ[μ] g) :
    inner ℂ b a = ∫ x, f x * star (g x) ∂μ := by
  refine integral_congr_ae ?_
  filter_upwards [ha, hb] with x h1 h2
  rw [h1, h2]; rfl
theorem orb_left {G : Type} [Group G] {U : Subgroup G} (F : G → ℂ) (inv : ∀ u ∈ U, ∀ g, F (g * u) = F g) (y : G ⧸ U) (u : U) :
    ∑ᶠ c ∈ MulAction.orbit U y, F (u.1 * c.out) = ∑ᶠ c ∈ MulAction.orbit U y, F c.out := by
  refine finsum_mem_eq_of_bijOn (u • ·) ⟨fun c h => MulAction.mem_orbit_of_mem_orbit u h, (MulAction.injective u).injOn,
    fun c h => ⟨_, MulAction.mem_orbit_of_mem_orbit u⁻¹ h, smul_inv_smul u c⟩⟩ fun c _ => ?_
  obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul U (u.1 * c.out)
  rw [← inv _ x.2 (u.1 * _), ← hx]
  exact congrArg (fun c : G ⧸ U => F (u • c).out) c.out_eq
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {Z : Fix k r} {Sg : Finset (RamanujanSelberg.Pl k)} {w w' β : RamanujanSelberg.G k r → ℂ} {v : RamanujanSelberg.Pl k}
attribute [local instance] Fix.h
theorem hecke_sum (y : GL (Fin r) (v.adicCompletion k)) : ∃ (ι : Type) (s : Finset ι) (x : ι → RamanujanSelberg.G k r),
    ∀ w, RamanujanSelberg.hecke v y w = fun g => ∑ i ∈ s, w (g * x i) :=
  ⟨_, _, _, fun _ => funext fun _ => finsum_mem_eq_finite_toFinset_sum _ (CapelliOperator.orb_fin (CapelliOperator.isOpen_integralPoints v) (CapelliOperator.isCompact_integralPoints v) (QuotientGroup.mk y))⟩
theorem hecke_rightTranslate (hw : ∀ x ∈ RamanujanSelberg.KO v r, ∀ g, w (g * RamanujanSelberg.finitePlaceEmbedding v x) = w g) {a : RamanujanSelberg.G k r} (ha : cpt v a ∈ RamanujanSelberg.KO v r) (y g) :
    RamanujanSelberg.hecke v y w (g * a) = RamanujanSelberg.hecke v y (fun g => w (g * a)) g := by
  have inv : ∀ u ∈ RamanujanSelberg.KO v r, ∀ x, w (g * a * RamanujanSelberg.finitePlaceEmbedding v (x * u)) = w (g * a * RamanujanSelberg.finitePlaceEmbedding v x) := fun u hu x => by
    rw [map_mul, ← mul_assoc, hw u hu]
  refine (orb_left (fun x => w (g * a * RamanujanSelberg.finitePlaceEmbedding v x)) inv _ ⟨_, inv_mem ha⟩).symm.trans (finsum_mem_congr rfl fun c _ => ?_)
  beta_reduce
  rw [← inv _ ha, mul_assoc g, ← P3.SmoothApproximation.jFin_mul, mul_assoc]
open Classical in
theorem cpt_jFin (x : GL (Fin r) _) : cpt v (RamanujanSelberg.finitePlaceEmbedding v x) = x :=
  P3.SmoothApproximation.Bump.map_emb _ _ (.id _) True (fun a => by exact RestrictedProduct.single_eq_same (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) v a) x
open Classical in
theorem cpt_jFin_ne {w} (ne : w ≠ v) (x : GL (Fin r) _) : cpt w (RamanujanSelberg.finitePlaceEmbedding v x) = 1 := .trans (Units.ext (Matrix.ext fun _ _ => by
  exact add_eq_left.2 (RestrictedProduct.single_eq_of_ne (fun w : RamanujanSelberg.Pl k => w.adicCompletionIntegers k) _ ne))) (map_one (cpt w))
theorem l2_hecke (hw : Z.L2 Sg w) (hv : v ∉ Sg) (y) : Z.L2 Sg (RamanujanSelberg.hecke v y w) := by
  obtain ⟨ι, s, x, e⟩ := hecke_sum y
  have := ArtinGaloisProofs.a12_unimod.g_right Z.μ
  have c i : Continuous fun g => w (g * x i) := hw.1.comp (continuous_id.mul continuous_const)
  refine ⟨?_, fun γ g => by simp only [e, mul_assoc, hw.2.1], fun u hu z hz g => ?_, ?_⟩
  · rw [e]; exact continuous_finsetSum _ fun i _ => c i
  · rw [hecke_rightTranslate (hw.2.2.1 v hv), funext (hw.2.2.1 u hu z hz)]
    by_cases h : v = u
    · subst h; rwa [cpt_jFin]
    · rw [cpt_jFin_ne (ne := h)]; exact one_mem _
  · rw [e]
    exact memLp_finsetSum _ fun i _ => memLp_iff.2 ((P3.SmoothApproximation.eLpNorm_mul Z.fd hw.2.1 _).trans_lt (memLp_iff.1 hw.2.2.2))
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end ArtinSoluble.X.Fr.CalcR
