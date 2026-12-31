import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.PadicHeckeCharacters
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.ArchimedeanParameter
import ArtinConjecture.SolubleLayers.Main.LayerFamilies.InducedEulerFactor
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Induced
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.X.D9.InducedApproximants
open Filter hiding mem_sup
open Polynomial NumberField Topology Main
open Main.LayerFamilies (mem_sup step_neg above pl tendsto_place_cofinite natCast_mem_place_iff satAt HasLog)
open ArtinGalois.Fam (Datum F0 SatAt)
open ArtinGalois.Data (stepWeights)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {A : F0 D} {Bz : Z.Base B.p}
open scoped Classical
variable {k : DworkFamily.St.Fld} [NumberField k] {n : ℕ} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form}

theorem euler_satAt (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) (h : π.IsUnitaryFormOf φ) :
    π.G = k.fixingSubgroup ∧ ArtinGalois.Aut.Sph φ ∧ ∀ v a, SatAt (pl k v) φ a → π.euler (π.pl v) = Z.ofRoots a := by
  have ev := @Z.Form.IsPar.eval_euler π
  have ex := π.exists_isPar
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  refine ⟨rfl, sp, fun v a ha => Polynomial.funext fun t => ?_⟩
  obtain ⟨V, hV⟩ := ex (pl k v)
  obtain ⟨Φ, hΦ⟩ := Z.Form.FC.exists_frob (LocalCorrespondence.lf (pl k v))
  refine (ev hV hΦ t).trans ?_
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  obtain ⟨u, e⟩ := (((smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 ha
  have top : V.inertiaInvariantsKerMonodromy = ⊤ := eq_top_iff.2 fun y _ => Z.Form.FC.mem_inertiaInvariants_ker_monodromy₂.2 ⟨Z.Form.FC.mem_inv.1 (u.2 ▸ trivial), by simp [u.1]⟩
  have k : (V.ρ Φ ^ 1).charpolyRev = Z.ofRoots ((V.ρ Φ).charpoly.roots.map (· ^ 1)) := Polynomial.map_id.symm.trans (ArtinSoluble.Z.charpolyRev_pow (.id ℂ) _ 1)
  simp only [pow_one, Multiset.map_id', e Φ hΦ] at k
  simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, mul_one]
  have d : (V.ρ Φ).charpolyRev.eval t = (1 - t • V.ρ Φ).det := (RingHom.map_det (evalRingHom t) _).trans (congrArg _ (by
    ext i j; by_cases h : i = j <;> simp [h, mul_comm t]))
  rw [← k, d, ← LinearMap.det_toLin', ← LinearMap.det_conj _ (.ofTop _ top), map_sub, map_smul, Matrix.toLin'_one]
  rfl

variable {η : A.Wax →* (Qp B.p)ˣ}

variable [ArtinGalois.Fam.CanP] {c : ArtinGalois.Fam.Coef B} {𝔊 : ArtinGalois.Fam.Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ0}

end ArtinSoluble.X.D9.InducedApproximants
