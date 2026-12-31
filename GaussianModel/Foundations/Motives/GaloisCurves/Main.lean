import GaussianModel.Foundations.Motives.GaloisCurves.Energy
import GaussianModel.Foundations.Motives.GaloisCurves.ThetaCode
import GaussianModel.Foundations.Statement.GaloisExtensions

noncomputable section
namespace GaussianFoundations.Motives
open Filter Set Integers Galois Places MeasureTheory GaloisCurveConstruction

namespace GaloisCurveConstruction
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L}

theorem Inside.periods_eq {N : Cover Θ Z} {D} {C : FullCurve D Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver D p, C.frob (p, v) ∈ N.act.periods v) (p) (g : p ∈ C.good) :
    ∀ᵐ v ∂placesOver D p, N.act.periods v = Subgroup.zpowers (C.frob (p, v)) := by
  filter_upwards [h p, C.apart_all p g] with v h s
  let H : Subgroup Z := ⟨⟨⟨N.act.periods v, fun a b ι _ B m => (N.act.val_mul b m _).trans (a ι B m)⟩, fun _ _ _ m => by rw [N.act.one_apply m]⟩,
    fun {u} a ι _ B m => by simpa [m] using (N.act.val_mul a m u⁻¹).symm⟩
  refine subset_antisymm (fun u m => ⟨⌊Z.pos u / Real.log p⌋, (mul_inv_eq_one.1 ?_).symm⟩) (Subgroup.zpowers_le (H := H).2 h)
  refine Separates.eq_one s C.rk_K ?_ fun w ψ o l =>
    (congrArg (val v ·) (i.act _ o l).symm).trans (H.mul_mem m (H.inv_mem (H.zpow_mem h _)) _ _ (i.mem ..))
  rw [Z.pos_mul, Z.pos_inv, Z.pos_zpow, C.pos_frob, ← sub_eq_add_neg, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ (log_prime_pos p))]
  exact Int.sub_floor_div_mul_lt _ (log_prime_pos p)

theorem belongsTo {N : Cover Θ Z} {C : FullCurve Θ.primes Z} (i : Inside N.act (.ofHom (.id Z)) C)
    (h : ∀ p, ∀ᵐ v ∂placesOver Θ.primes p, C.frob (p, v) ∈ N.act.periods v) : C.BelongsTo N := ⟨i.mem, i.act, i.periods_eq h⟩

structure Energies (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (E : ∀ ⦃Z⦄, Cover Θ Z → (Z → ℝ) → ENNReal) : Prop where
  pull {Z Z' : Flow} {M : Cover Θ Z} {N : Cover Θ Z'} {q ψ} : Z'.Lie → Restricts M N q → Rules.IsOpenProfile ψ → E M (ψ ∘ q) = E N ψ
  curve {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N ∧ c.energy = E N ∧
    ∀ p, (∀ᵐ v ∂placesOver Θ.primes p, ∀ u ∈ N.act.periods v, Z.pos u = 0 → u = 1) → p ∈ c.good
  tower : ∃ (Z : Flow) (M : Cover Θ Z) (T : Tower F M.act), ∀ {Z' : Flow} {N : Cover Θ Z'} {q} (h), Restricts M N q →
    (T.curve q h).BelongsTo N ∧ ∀ ψ, Rules.IsOpenProfile ψ → (T.curve q h).energy ψ = E N ψ

end GaloisCurveConstruction

structure Supplies {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L) (F : Frobenii Θ.primes) : Prop where
  curves {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ c : FullCurve Θ.primes Z, c.BelongsTo N
  composita (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (M : Cover Θ Z'), HasTower F M ∧ ∀ i, (N i).field ≤ M.field
  countable {Ω : SubField L} {ι α : Type} [Finite ι] [Countable α] {X : α → L.Sub ι} : IsClosure Θ.field Ω → (∀ a, Ω (X a)) →
    ∃ (Z : Flow) (M : Cover Θ Z), HasTower F M ∧ ∀ a, M.field (X a)
  energies : ∃ E, Energies Θ F E
  spread : Spread Θ Θ.primes

end GaussianFoundations.Motives
