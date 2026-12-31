import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.CocycleExtension
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [Fact p.Prime] {I J : Type} [Finite I]
theorem continuous_padicInt_to_padicComplex₃ : Continuous (zC p) := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
end
section
variable {V R : Type} [Group V] [CommRing R]
theorem exists_freeGroup_cochain_with_values {I : Type} (x : I → V) (ω : V →* R) (z : V → V → R) (z1 : ∀ a, z 1 a = 0) (z2 : ∀ a b c, z a b + z (a * b) c = ω a * z b c + z a (b * c)) (w : I → R) :
    ∃ B : FreeGroup I → R, (∀ i, B (.of i) = w i) ∧ ∀ s t, B (s * t) = B s + ω (FreeGroup.lift x s) * B t + z (FreeGroup.lift x s) (FreeGroup.lift x t) := by
  let E := cocycleExtensionType (A := ⊤) (ψ := ω) (z := fun a b => ⟨z a b, trivial⟩) ⟨fun _ _ _ => trivial, fun a => Subtype.ext (z1 a), z2⟩
  let φ : FreeGroup I →* E := FreeGroup.lift fun i => (⟨w i, trivial⟩, x i)
  have o : ∀ i, φ (.of i) = (⟨w i, trivial⟩, x i) := fun i => FreeGroup.lift_apply_of
  have : (MonoidHom.mk' (fun a : E => a.2) fun _ _ => rfl).comp φ = FreeGroup.lift x := FreeGroup.ext_hom _ _ fun i => (congrArg (·.2) (o i)).trans (FreeGroup.lift_apply_of (f := x) (x := i)).symm
  exact ⟨fun a => (φ a).1.1, fun i => congrArg (·.1.1) (o i), fun a b => by rw [← this]; simp only [map_mul]; rfl⟩
theorem exists_characters_of_finite_abelian_quotient {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (U : Subgroup V) [U.Normal] [U.FiniteIndex] (h : ∀ a b, a * b * a⁻¹ * b⁻¹ ∈ U) : ∃ (I : Type) (_ : CommGroup I) (_ : Fintype I) (ψ : I →* V →* F),
    Function.Injective ψ ∧ (∀ φ, (∃ i, ψ i = φ) ↔ U ≤ φ.ker) ∧ ∀ y, (y ∈ U → ∑ i, ψ i y = U.index) ∧ (y ∉ U → ∑ i, ψ i y = 0) := by
  let _ : CommGroup (V ⧸ U) := { QuotientGroup.Quotient.group U with
    mul_comm := fun a b => QuotientGroup.induction_on a fun a => QuotientGroup.induction_on b fun b => QuotientGroup.eq.2 (by simpa [mul_assoc] using h b⁻¹ a⁻¹) }
  have : NeZero (Monoid.exponent (V ⧸ U)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have c := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (V ⧸ U) F
  have : Finite ((V ⧸ U) →* Fˣ) := Nat.finite_of_card_ne_zero (c ▸ Nat.card_pos.ne')
  have := Fintype.ofFinite ((V ⧸ U) →* Fˣ)
  let ψ : ((V ⧸ U) →* Fˣ) →* V →* F := ⟨⟨fun i => (Units.coeHom F).comp (i.comp (QuotientGroup.mk' U)), rfl⟩, fun _ _ => rfl⟩
  have k : ∀ i, ∀ y ∈ U, ψ i y = 1 := fun i y m => show (i y).1 = 1 by simp [(QuotientGroup.eq_one_iff y).2 m]
  refine ⟨_, inferInstance, this, ψ, fun i j e => QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun y => Units.ext (DFunLike.congr_fun e y)), fun φ => ⟨?_, fun m => ?_⟩, fun y => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    exact k i
  · exact ⟨QuotientGroup.lift U φ.toHomUnits fun y t => Units.ext (m t), rfl⟩
  · simp [k _ y m, ← Nat.card_eq_fintype_card, c, Subgroup.index]
  · obtain ⟨i, t⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (V ⧸ U) F (mt (QuotientGroup.eq_one_iff y).1 m)
    exact sum_hom_units_eq_zero (ψ.flip y) fun e => t (Units.ext (DFunLike.congr_fun e i))
end
end ProPGrothendieck.IR
