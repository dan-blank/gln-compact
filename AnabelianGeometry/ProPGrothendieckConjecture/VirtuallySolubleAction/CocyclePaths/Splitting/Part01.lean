import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.CocyclePaths.Splitting.Dichotomy
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.SplittingUniqueness.TrivialStepRank
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Descent
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Lemmas.Part05

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {U O : Subgroup Q}
omit [TopologicalSpace Q] in
theorem restrictions_eq_range {ι : Type} {K : Subgroup (MulAut Q)} {σ : ι → U → U} (f : ι → MulAut Q) (h : ∀ k, k ∈ K ↔ ∃ i, f i = k) (e : ∀ i y, (σ i y).1 = f i y) : rs K U = Set.range σ :=
  Set.ext fun s => ⟨fun ⟨k, m, o⟩ => ((h k).1 m).imp fun i w => funext fun y => Subtype.ext (by rw [e, o, w]), by rintro ⟨i, rfl⟩; exact ⟨_, (h _).2 ⟨i, rfl⟩, e i⟩⟩
omit [TopologicalSpace Q] in
theorem derived_le_derived_of_le₂ {K K' : Subgroup (MulAut Q)} (h : K ≤ K') {d d' : ℕ} (l : d' ≤ d) : dr K d ≤ dr K' d' := by
  have a : ∀ d, dr K d ≤ dr K' d := fun d => by
    induction d with
    | zero => rwa [dr_zero, dr_zero]
    | succ d i => rw [dr_succ, dr_succ]; exact Subgroup.commutator_mono i i
  exact (a d).trans (Subgroup.map_mono (derivedSeries_antitone _ l))
theorem exists_open_subgroup_torsion_characters_iff_le_ker [IsTopologicalGroup Q] (m : ℕ) [NeZero m] (oU : IsOpen (U : Set Q)) (oO : IsOpen (O : Set Q)) (mem : ∀ y, y ∈ O ↔ y ∈ U ∧ ∀ f : Q → ZMod m, IsZeroExtendedHom U f → f y = 0) :
    (∀ y : U, y ^ m ∈ O.subgroupOf U) ∧ (∀ a b : U, a * b * a⁻¹ * b⁻¹ ∈ O.subgroupOf U) ∧ ∀ ζ : Pt p U, ζ ∈ FiniteOrderCharacters₂ p U ∧ ζ ^ m = 1 ↔ O.subgroupOf U ≤ ζ.ker := by
  have k : ∀ y : U, (∀ t : U →* Multiplicative (ZMod m), t y = 1) → y.1 ∈ O := fun y t => (mem _).2 ⟨y.2, fun f s => t (.mk' (fun x => .ofAdd (f x)) fun u v => congrArg Multiplicative.ofAdd (s.2.2 _ u.2 _ v.2))⟩
  have pw : ∀ y : U, y ^ m ∈ O.subgroupOf U := fun y => k (y ^ m) fun t => by
    rw [map_pow, ← ofAdd_toAdd (t y), ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  refine ⟨pw, fun a b => k (a * b * a⁻¹ * b⁻¹) fun t => by simp, fun ζ => ⟨fun ⟨c, z⟩ y o => ?_, fun s => ⟨(IsLocallyConstant.iff_exists_open _).2 fun y => ⟨_, (oO.preimage continuous_subtype_val).preimage (continuous_const_mul y⁻¹), by simp, fun w n => by
    rw [← mul_inv_cancel_left y w, map_mul, show ζ (y⁻¹ * w) = 1 from s n, mul_one]⟩, MonoidHom.ext fun y => (map_pow ζ y m).symm.trans (s (pw y))⟩⟩⟩
  have : NeZero (m : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 (NeZero.ne m)⟩
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] m
  let χ : ZMod m → ℂ_[p] := fun a => w ^ a.val
  have e : ∀ y, χ (Function.invFun χ (ζ y)) = ζ y := fun y => Function.invFun_eq ((hw.eq_pow_of_pow_eq_one (DFunLike.congr_fun z y)).elim fun i a => ⟨i, by simp only [χ, ZMod.val_natCast, Nat.mod_eq_of_lt a.1, a.2]⟩)
  obtain ⟨f, f1, f2⟩ := exists_extension_of_additive_on_open oU (fun y => Function.invFun χ (ζ y)) (IsLocallyConstant.comp c (Function.invFun χ)).continuous fun a b => ZMod.val_injective _ (hw.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hw.pow_eq_one, pow_add]; exact (e _).trans ((map_mul ..).trans (congrArg₂ _ (e a).symm (e b).symm))))
  rw [MonoidHom.mem_ker, ← e, ← f2, ((mem y.1).1 o).2 f f1]
  simp [χ]
end
end ProPGrothendieck.VirtuallySolubleAction
