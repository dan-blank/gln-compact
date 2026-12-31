import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.ProPGroups.FreeFinitelyGenerated
import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.CharacterConjugation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TsenAndLineGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.CanonicalGenerators
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkAtInfinityStatements

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Chi Eps Geo Ine IsPlaceOverPoint ClosedCyclicSubgroup₂)
open AbsoluteGrothendieck.GenusZeroProLGluing

theorem exists_compatible_rootsOfUnity (k : Type) [Field k] [CharZero k] : ∃ ε : ℕ+ → Kb k, Eps ε := by
  have step : ∀ (n : ℕ) (a : {a : Kb k // IsPrimitiveRoot a (n + 1).factorial}),
      ∃ b : {a : Kb k // IsPrimitiveRoot a (n + 2).factorial}, b.1 ^ (n + 2) = a.1 := fun n a => by
    have : NeZero (n + 2).factorial := ⟨(Nat.factorial_pos _).ne'⟩
    have : NeZero (n + 1).factorial := ⟨(Nat.factorial_pos _).ne'⟩
    obtain ⟨c, hc⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Kb k) (n + 2).factorial
    have h1 : IsPrimitiveRoot (c ^ (n + 2)) (n + 1).factorial :=
      hc.pow (Nat.factorial_pos _) (Nat.factorial_succ (n + 1))
    obtain ⟨i, -, hi, e⟩ := (h1.isPrimitiveRoot_iff).1 a.2
    obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective (n := (n + 1).factorial) (m := (n + 2).factorial)
      (Nat.factorial_dvd_factorial (by omega)) (ZMod.unitOfCoprime i hi)
    refine ⟨⟨c ^ (u : ZMod (n + 2).factorial).val, hc.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)⟩, ?_⟩
    have h2 : (((u : ZMod (n + 2).factorial).val : ℕ) : ZMod (n + 1).factorial) = (i : ℕ) := by
      have := congrArg Units.val hu
      simpa [ZMod.unitsMap_def] using this
    show (c ^ _) ^ _ = _
    rw [← e, pow_right_comm, ← pow_mod_orderOf, ← pow_mod_orderOf _ i, ← h1.eq_orderOf,
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2]
  choose nx hnx using step
  let η : ∀ n : ℕ, {a : Kb k // IsPrimitiveRoot a (n + 1).factorial} := fun n =>
    Nat.rec ⟨1, by simp⟩ (fun n a => nx n a) n
  have hη : ∀ n j : ℕ, ∀ c : ℕ, (n + j + 1).factorial = (n + 1).factorial * c → (η (n + j)).1 ^ c = (η n).1 := by
    intro n j
    induction j with
    | zero =>
      intro c hc
      have : c = 1 := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n + 1)) (by rw [mul_one]; exact hc.symm)
      rw [this, pow_one]; rfl
    | succ j ih =>
      intro c hc
      obtain ⟨d, hd⟩ : (n + 1).factorial ∣ (n + j + 1).factorial := Nat.factorial_dvd_factorial (by omega)
      have : c = (n + j + 2) * d := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n + 1)) (by
        rw [← hc, ← add_assoc, Nat.factorial_succ (n + j + 1), hd]; ring)
      rw [this, pow_mul, ← ih d hd]
      exact congrArg (· ^ d) (hnx (n + j) (η (n + j)))
  have hd : ∀ M : ℕ+, (M : ℕ) ∣ ((M : ℕ) + 1).factorial := fun M => Nat.dvd_factorial M.pos (by omega)
  refine ⟨fun M => (η M).1 ^ (((M : ℕ) + 1).factorial / M), fun M => (η M).2.pow (Nat.factorial_pos _)
    (Nat.div_mul_cancel (hd M)).symm, fun M N => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ((M * N : ℕ+) : ℕ) = M + j :=
    Nat.exists_eq_add_of_le (by rw [PNat.mul_coe]; exact Nat.le_mul_of_pos_right _ N.pos)
  obtain ⟨c, hc⟩ : ((M : ℕ) + 1).factorial ∣ (M + j + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have h1 := Nat.div_mul_cancel (hd (M * N))
  have h2 := Nat.div_mul_cancel (hd M)
  show ((η ((M * N : ℕ+) : ℕ)).1 ^ _) ^ _ = (η M).1 ^ _
  rw [← hη M j c hc, ← pow_mul, ← pow_mul, ← hj]
  congr 1
  refine Nat.eq_of_mul_eq_mul_right M.pos ?_
  rw [mul_assoc c, h2, mul_comm c, ← hc, ← hj, mul_assoc, mul_comm (N : ℕ), ← PNat.mul_coe, h1]

end AbsoluteGrothendieck.ThricePuncturedLine
