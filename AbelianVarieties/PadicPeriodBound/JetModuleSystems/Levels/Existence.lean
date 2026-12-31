import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part01
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.SeriesMatrices.SmallSubspaces
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.ReadingTruncation
import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.DegreeExists
import AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetSums.JetSystems
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.CountBounds
import AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimesModFour.ResiduesModPrimePowers

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open MumfordTateTateForms.V (UniversalCover₂)
open PeriodBoundJetGap (Fld)
open JetTheory (NameSampleSpace Ren coord iv nm)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
theorem names {R C : Type} [Fintype R] [DecidableEq R] [Fintype C] {N : ℕ} [NeZero N] (h : 2 ≤ N) {f : R → ℕ} (hf : f.Injective) (μ g : C → ℕ) (ne : ∀ e s, g s ≠ f e) :
    ∃ π : (Aff R C (ZMod N))ˣ →* Ren, ∀ u ω, (fun e => coord N (f e) ((π u).1 ω)) = u.1.app (fun e => coord N (f e) ω) (fun s => iv (coord (μ s) (g s)) ω) ∧
      ∀ a, (∀ e, a ≠ nm N (f e)) → (π u).1 ω a = ω a := by
  have ex : ∀ (z : R → ZMod N) (ω : NameSampleSpace), ∃ ω' : NameSampleSpace, (fun e => coord N (f e) ω') = z ∧ ∀ a, (∀ e, a ≠ nm N (f e)) → ω' a = ω a := fun z ω => by
    refine ⟨fun a => if p : ∃ e, nm N (f e) = a then p.choose_spec ▸ (JetTheory.Vars.letter h _).symm (z p.choose) else ω a, funext fun e => ?_,
      fun a p => dif_neg fun ⟨e, q⟩ => p e q.symm⟩
    have : ∀ e' (p : nm N (f e') = nm N (f e)), JetTheory.Vars.letter h _ (p ▸ (JetTheory.Vars.letter h _).symm (z e')) = z e := fun e' p => by
      obtain rfl := hf (congrArg Prod.snd p); simp
    rw [JetTheory.Vars.coord_eq h, dif_pos ⟨e, rfl⟩, this]
  have on : ∀ {ω ω' : NameSampleSpace}, (fun e => coord N (f e) ω) = (fun e => coord N (f e) ω') → ∀ a, ((∀ e, a ≠ nm N (f e)) → ω a = ω' a) → ω a = ω' a := fun p a q => by
    by_cases r : ∃ e, a = nm N (f e)
    · obtain ⟨e, rfl⟩ := r; exact (JetTheory.Vars.letter h _).injective (congrFun p e)
    · exact q fun e a => r ⟨e, a⟩
  choose t t₁ t₂ using fun (u : Aff R C (ZMod N)) ω => ex (u.app (fun e => coord N (f e) ω) fun s => iv (coord (μ s) (g s)) ω) ω
  have t₃ : ∀ u ω s, iv (coord (μ s) (g s)) (t u ω) = iv (coord (μ s) (g s)) ω := fun u ω s => by
    simp only [iv, coord, t₂ u ω (nm (μ s) (g s)) fun e p => ne e s (congrArg Prod.snd p)]
  have one : ∀ z ξ, (1 : Aff R C (ZMod N)).app z ξ = z := fun _ _ => by simp [Aff.app]
  have mul : ∀ (u u' : Aff R C (ZMod N)) z ξ, (u * u').app z ξ = u.app (u'.app z ξ) ξ := fun _ _ _ _ => by simp [Aff.app, Matrix.add_mulVec, Matrix.mulVec_add, add_assoc]
  let π : (Aff R C (ZMod N))ˣ →* Equiv.Perm NameSampleSpace := MonoidHom.toHomPerm
    { toFun u := t u.1
      map_one' := funext fun ω => funext fun a => on (ω' := ω) ((t₁ 1 ω).trans (one _ _)) a (t₂ _ _ a)
      map_mul' u u' := funext fun ω => funext fun a => on (ω' := t u.1 (t u'.1 ω)) ((t₁ (u.1 * u'.1) ω).trans ((mul _ _ _ _).trans (by rw [t₁, t₁]; simp only [t₃]))) a
        fun p => (t₂ _ _ a p).trans ((t₂ _ _ a p).trans (t₂ _ _ a p)).symm }
  refine ⟨π.codRestrict _ fun u => ⟨Finset.univ.image (fun e => nm N (f e)) ∪ Finset.univ.image fun s => nm (μ s) (g s),
    fun ω => funext fun a => t₂ _ _ _ fun e p => a.2 (Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, p.symm⟩)), fun ω ω' p => funext fun a => on (ω := t u.1 ω) (ω' := t u.1 ω') ?_ a.1 fun q => ?_⟩, fun u ω => ⟨t₁ _ _, t₂ _ _⟩⟩
  · have a : ∀ e, ω (nm N (f e)) = ω' (nm N (f e)) := fun e => congrFun p ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    have b : ∀ s, ω (nm (μ s) (g s)) = ω' (nm (μ s) (g s)) := fun e => congrFun p ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ e))⟩
    rw [t₁, t₁]; simp only [iv, coord, a, b]
  · rw [t₂ _ _ _ q, t₂ _ _ _ q]; exact congrFun p a

end JetModuleSystems.S
