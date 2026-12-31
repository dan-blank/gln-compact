import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {O : Subgroup Q}
theorem exists_injective_hom_zmod_prime_pow {H : Type} [Group H] (c : Nat.card H = p) {n : ℕ} (h : 1 ≤ n) : ∃ ι : H →* Multiplicative (ZMod (p ^ n)), Function.Injective ι := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨K, k⟩ := Sylow.exists_subgroup_card_pow_prime (G := Multiplicative (ZMod (p ^ n))) p (n := 1) (by simpa using dvd_pow_self p (by omega))
  exact ⟨K.subtype.comp (mulEquivOfPrimeCardEq c (k.trans (pow_one p))).toMonoidHom, K.subtype_injective.comp (MulEquiv.injective _)⟩
theorem exists_frattini_sublayer {I : Type} [Finite I] (x : I → O) (cr : IsOpenCharacteristicSubgroup O) (dn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, x i ∈ D) → ∀ y, y ∈ D) {n : ℕ} (h : 1 ≤ n) :
    ∃ O' : Subgroup Q, (∀ y, y ∈ O' ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0) ∧ IsOpenCharacteristicSubgroup O' ∧
      ∀ (H : Type) [Group H] (t : O →* H), Nat.card H = p → IsLocallyConstant t → ∀ y : O, y.1 ∈ O' → t y = 1 := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  let T : {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} → O →* Multiplicative (ZMod (p ^ n)) := fun f => .mk' (fun x => ofAdd (f.1 x)) fun u v => congrArg ofAdd (f.2.2.2 _ u.2 _ v.2)
  have cT : ∀ f, Continuous (T f) := fun f => continuous_ofAdd.comp (f.2.1.comp continuous_subtype_val)
  have : Finite {f : Q → ZMod (p ^ n) // IsZeroExtendedHom O f} := .of_injective (fun f i => T f (x i)) fun f f' e => Subtype.ext (funext fun y => by
    by_cases m : y ∈ O
    · exact dn ((T f).eqLocus (T f')) (isClosed_eq (cT f) (cT f')) (congrFun e) ⟨y, m⟩
    · exact (f.2.2.1 y m).trans (f'.2.2.1 y m).symm)
  have mem : ∀ y, y ∈ (⨅ f, (T f).ker).map O.subtype ↔ y ∈ O ∧ ∀ f : Q → ZMod (p ^ n), IsZeroExtendedHom O f → f y = 0 := fun y =>
    ⟨by rintro ⟨y, m, rfl⟩; exact ⟨y.2, fun f a => Subgroup.mem_iInf.1 m ⟨f, a⟩⟩, fun a => ⟨⟨y, a.1⟩, Subgroup.mem_iInf.2 fun f => a.2 _ f.2, rfl⟩⟩
  refine ⟨_, mem, ⟨cr.1.isOpenMap_subtype_val _ ?_, fun κ hκ u hu => ?_⟩, fun H _ t c l y m => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage (cT f)
  · rw [mem] at hu ⊢
    refine ⟨cr.2 κ hκ u hu.1, fun f hf => ?_⟩
    obtain ⟨f', hf', e⟩ := exists_extension_of_additive_on_open cr.1 (fun x => f (κ x)) (hf.1.comp (hκ.comp continuous_subtype_val))
      fun x y => by rw [Subgroup.coe_mul, map_mul]; exact hf.2.2 _ (cr.2 κ hκ _ x.2) _ (cr.2 κ hκ _ y.2)
    exact (e ⟨u, hu.1⟩).symm.trans (hu.2 f' hf')
  · obtain ⟨ι, i⟩ := exists_injective_hom_zmod_prime_pow c h
    obtain ⟨f, hf, e⟩ := exists_extension_of_additive_on_open cr.1 (fun x => (ι (t x)).toAdd) (l.comp fun v => (ι v).toAdd).continuous fun x y => by simp
    exact i (((e y).symm.trans (((mem _).1 m).2 f hf) : ι (t y) = 1).trans (map_one ι).symm)
end
end ProPGrothendieck.IR
