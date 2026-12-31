import ForMathlib.NumberTheory.NumberField.ResidueField

noncomputable section
namespace AlgebraicNumberTheory
open NumberField IsDedekindDomain
open scoped Classical Pointwise

set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem inertiaDeg_dvd_of_forall_pow_eq (w : NonzeroPrime L) (k : ℕ)
    (h : ∀ x : 𝓞 L ⧸ w.asIdeal, x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ k) = x) : w.asIdeal.inertiaDeg (𝓞 K) ∣ k := by
  have hf : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos _ _
  have h1 : ∀ (m : ℕ) (x : 𝓞 L ⧸ w.asIdeal), x ^ (Ideal.absNorm w.asIdeal ^ m) = x := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, pow_absNorm_eq_self]
  by_contra hd
  have hr : 0 < k % w.asIdeal.inertiaDeg (𝓞 K) := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  refine absurd (inertiaDeg_le_of_forall_pow_eq w _ hr fun x => ?_) (not_le.mpr (Nat.mod_lt _ hf))
  have := h x
  rwa [← Nat.div_add_mod k (w.asIdeal.inertiaDeg (𝓞 K)), pow_add, pow_mul, pow_mul (Ideal.absNorm _), Ideal.absNorm_pow_inertiaDeg, h1] at this

def IsFrobeniusPowerAt (j : ℕ) (w : NonzeroPrime L) (g : Gal(L/K)) : Prop :=
  ∀ x : 𝓞 L, Ideal.Quotient.mk w.asIdeal (g • x) = Ideal.Quotient.mk w.asIdeal x ^ (Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ j)

theorem isFrobeniusPowerAt_one_iff (w : NonzeroPrime L) (g : Gal(L/K)) : IsFrobeniusPowerAt 1 w g ↔ IsArithFrobAt (𝓞 K) g w.asIdeal := by
  refine forall_congr' fun x => ?_
  rw [pow_one, ← map_pow, Ideal.Quotient.eq]
  rfl

section
variable {E : Type} [Field E] [NumberField E] [Algebra K E] [Algebra E L] [IsScalarTower K E L]

theorem isFrobeniusPowerAt_restrictScalars_iff (k : ℕ) (u : NonzeroPrime L) (h : Gal(L/E)) :
    IsFrobeniusPowerAt ((u.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K) * k) u (h.restrictScalars K) ↔ IsFrobeniusPowerAt k u h := by
  unfold IsFrobeniusPowerAt
  rw [pow_mul, ← under_under_eq (L := E), Ideal.absNorm_pow_inertiaDeg]
  rfl

theorem IsFrobeniusPowerAt.inertiaDeg_dvd {j : ℕ} {u : NonzeroPrime L} {h : Gal(L/E)} (H : IsFrobeniusPowerAt j u (h.restrictScalars K)) :
    (u.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K) ∣ j := by
  refine inertiaDeg_dvd_of_forall_pow_eq _ _ fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 := H (algebraMap (𝓞 E) (𝓞 L) a)
  have h2 : h.restrictScalars K • algebraMap (𝓞 E) (𝓞 L) a = algebraMap (𝓞 E) (𝓞 L) a :=
    Subtype.ext (h.commutes (a : E))
  rw [h2, ← map_pow, ← map_pow, eq_comm, Ideal.Quotient.eq, ← map_sub] at h1
  rw [under_under_eq, ← map_pow, Ideal.Quotient.eq]
  exact h1

end

end AlgebraicNumberTheory
