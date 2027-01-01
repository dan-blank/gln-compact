import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Statements

noncomputable section
namespace ProPGrothendieck.MarkedLine
open Filter Topology
theorem exists_prod_single_sub_one_eq_zero_of_isPGroup (p : ℕ) [hp : Fact p.Prime] (P : Type) [Group P] [Finite P] (hP : IsPGroup p P) :
    ∃ N, ∀ w : List P, w.length = N → (w.map fun g => (MonoidAlgebra.single g 1 - 1 : MonoidAlgebra (ZMod p) P)).prod = 0 := by
  set B := MonoidAlgebra (ZMod p) P
  let d : P → B := fun g => MonoidAlgebra.single g 1 - 1
  have up : ∀ k (b : B), (∀ w : List P, w.length = k → (w.map d).prod * b = 0) → ∀ w : List P, w.length = k + 1 → (w.map d).prod * b = 0 := by
    intro k b h w hw
    cases w with
    | nil => simp at hw
    | cons a w => rw [List.map_cons, List.prod_cons, mul_assoc, h w (by simpa using hw), mul_zero]
  let A : ℕ → Submodule B B := fun k =>
    { carrier := {b | ∀ w : List P, w.length = k → (w.map d).prod * b = 0}
      add_mem' := fun ha hb w h => by rw [mul_add, ha w h, hb w h, add_zero]
      zero_mem' := fun _ _ => mul_zero _
      smul_mem' := fun c b hb w h => by
        rw [smul_eq_mul]
        induction c using MonoidAlgebra.induction_on with
        | of g =>
          have := up k b hb (w ++ [g]) (by simp [h])
          simpa [d, mul_sub, sub_mul, hb w h, mul_assoc] using this
        | add x y hx hy => rw [add_mul, mul_add, hx, hy, add_zero]
        | smul r x hx => rw [smul_mul_assoc, mul_smul_comm, hx, smul_zero] }
  have : Finite B := Module.finite_of_finite (ZMod p)
  have : Finite (Submodule B B) := Finite.of_injective _ SetLike.coe_injective
  by_contra hn
  refine not_strictMono_of_wellFoundedGT A (strictMono_nat_of_lt_succ fun k => lt_of_le_not_ge (up k) fun hk => ?_)
  let _ : MulAction P (B ⧸ A k) := MulAction.compHom _ (MonoidAlgebra.of (ZMod p) P)
  have h1 : (A k).mkQ 1 ≠ 0 := fun h => hn ⟨k, fun w hw => by simpa using ((Submodule.Quotient.mk_eq_zero _).1 h : _ ∈ A k) w hw⟩
  have h2 : p • (A k).mkQ 1 = 0 := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, map_zero]
  have : Finite (B ⧸ A k) := Finite.of_surjective _ (A k).mkQ_surjective
  obtain ⟨b, hb, h0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point (B ⧸ A k) ((addOrderOf_eq_prime h2 h1).symm.dvd.trans (addOrderOf_dvd_natCard ((A k).mkQ 1))) (a := 0)
    fun g => smul_zero (MonoidAlgebra.of (ZMod p) P g)
  obtain ⟨b, rfl⟩ := (A k).mkQ_surjective b
  refine h0 ((Submodule.Quotient.mk_eq_zero _).2 (hk fun w hw => ?_)).symm
  obtain ⟨w, g, rfl⟩ := (List.eq_nil_or_concat' w).resolve_left (by rintro rfl; simp at hw)
  have h3 : MonoidAlgebra.of (ZMod p) P g • (A k).mkQ b = (A k).mkQ b := hb g
  rw [← map_smul, ← sub_eq_zero, ← map_sub] at h3
  have := ((Submodule.Quotient.mk_eq_zero _).1 h3 : _ ∈ A k) w (by simpa using hw)
  simpa [d, sub_mul, mul_assoc] using this
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
end ProPGrothendieck.MarkedLine
