import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

variable (p) in
theorem padicComplex_exists_isPrimitiveRoot_pow_one : ∃ ξ : ℂ_[p], IsPrimitiveRoot ξ (p ^ 1) := by
  have : HasEnoughRootsOfUnity (PadicAlgCl p) (p ^ 1) := hasEnoughRootsOfUnity_padicAlgCl_prime_pow 1
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ 1)
  exact ⟨_, hξ.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective⟩

variable (p) in
def compatRootOfUnity : ℕ → ℂ_[p]
  | 0 => 1
  | 1 => Classical.choose (padicComplex_exists_isPrimitiveRoot_pow_one p)
  | n + 2 => Classical.choose (IsAlgClosed.exists_pow_nat_eq (compatRootOfUnity (n + 1)) hp.out.pos)

theorem compatRootOfUnity_one : IsPrimitiveRoot (compatRootOfUnity p 1) (p ^ 1) :=
  Classical.choose_spec (padicComplex_exists_isPrimitiveRoot_pow_one p)

theorem compatRootOfUnity_succ (n : ℕ) : compatRootOfUnity p (n + 1) ^ p = compatRootOfUnity p n := by
  rcases n with _ | n
  · have h := (compatRootOfUnity_one (p := p)).pow_eq_one
    rw [pow_one] at h
    rw [h]; rfl
  · exact Classical.choose_spec
      (IsAlgClosed.exists_pow_nat_eq (compatRootOfUnity p (n + 1)) hp.out.pos)

theorem isPrimitiveRoot_pow_succ_of_pow_eq {ξ η : ℂ_[p]} {k : ℕ} (hk : 1 ≤ k) (hη : IsPrimitiveRoot η (p ^ k))
    (h : ξ ^ p = η) : IsPrimitiveRoot ξ (p ^ (k + 1)) := by
  have h1 : ξ ^ (p ^ (k + 1)) = 1 := by rw [pow_succ', pow_mul, h, hη.pow_eq_one]
  have hne : ξ ^ (p ^ k) ≠ 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ', pow_mul, h]
    exact hη.pow_ne_one_of_pos_of_lt (pow_pos hp.out.pos j).ne'
      (Nat.pow_lt_pow_right hp.out.one_lt (by omega))
  obtain ⟨i, hi, hio⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h1)
  have hik : i = k + 1 := by
    by_contra hne'
    apply hne
    rw [← orderOf_dvd_iff_pow_eq_one, hio]
    exact pow_dvd_pow p (by omega)
  rw [hik] at hio
  rw [← hio]
  exact IsPrimitiveRoot.orderOf ξ

theorem compatRootOfUnity_prim (n : ℕ) : IsPrimitiveRoot (compatRootOfUnity p n) (p ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact IsPrimitiveRoot.one
  | succ n ih =>
    rcases n with _ | n
    · exact compatRootOfUnity_one
    · exact isPrimitiveRoot_pow_succ_of_pow_eq (by omega) ih (compatRootOfUnity_succ (n + 1))

theorem padicInertiaSubgroup_smul_def (σ : padicInertiaSubgroup p) (x : ℂ_[p]) : σ • x = (σ : padicAbsGaloisGroup p) • x := rfl

theorem padicInertiaSubgroup_smul_mul (σ : padicInertiaSubgroup p) (x y : ℂ_[p]) : σ • (x * y) = σ • x * σ • y :=
  map_mul (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x y

theorem smul_mul_grp (σ τ : padicInertiaSubgroup p) (x : ℂ_[p]) : (σ * τ) • x = σ • (τ • x) := by
  rw [padicInertiaSubgroup_smul_def, padicInertiaSubgroup_smul_def, padicInertiaSubgroup_smul_def, Subgroup.coe_mul]
  exact mul_smul _ _ _

theorem padicInertiaSubgroup_smul_pow (σ : padicInertiaSubgroup p) (x : ℂ_[p]) (m : ℕ) : σ • (x ^ m) = (σ • x) ^ m :=
  map_pow (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) x m

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
