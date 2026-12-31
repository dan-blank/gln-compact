import Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Defs
import Reciprocity.FontaineMazur.Comparison.NonnegativeWeights.Examples

open Matrix Topology Filter TensorProduct
open FontaineMazurTheory.Checks.NonnegWeightExamples (completedAction)
open scoped FontaineMazurTheory.Checks.NonnegWeightExamples

noncomputable section

namespace FontaineMazurTheory.Checks.SerreFactorWeights

variable {F : Type} [Field F] [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e : AlgebraicClosure F →+* PadicAlgCl ℓ} {h h' : Multiset ℕ} {g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])} {σ : Gal(AlgebraicClosure F/F)}

def cyclo (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter (PadicAlgCl ℓ) ℓ g.toRingEquiv).val

theorem cyclo_ne_zero (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : cyclo g ≠ 0 := (_root_.map_ne_zero _).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _))

theorem cyclo_mul (g u : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) : cyclo (g * u) = cyclo g * cyclo u := by
  unfold cyclo
  rw [show (g * u).toRingEquiv = g.toRingEquiv * u.toRingEquiv from rfl, map_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem cyclo_eq (comm : ∀ y, e (σ y) = g (e y)) : cyclo g = algebraMap ℚ_[ℓ] ℂ_[ℓ] (TateTwistExamples.chi F ℓ σ).val := by
  refine congrArg (fun u : ℤ_[ℓ] => algebraMap ℚ_[ℓ] ℂ_[ℓ] u) (PadicInt.ext_of_toZModPow.1 fun n => ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) (ℓ ^ n)
  have prim := hζ.map_of_injective e.injective
  refine ZMod.val_injective _ (prim.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_)
  rw [← cyclotomicCharacter.spec ℓ g.toRingEquiv _ prim.pow_eq_one, ← map_pow e]
  exact (comm ζ).symm.trans (congrArg e (cyclotomicCharacter.spec ℓ σ.toRingEquiv _ hζ.pow_eq_one))

theorem tate_near_one (e : AlgebraicClosure F →+* PadicAlgCl ℓ) {n : ℤ} {z : ℂ_[ℓ]} (ne : z ≠ 0)
    (near : ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, cyclo g ^ n * completedAction g z = z) : n = 0 := by
  classical
  let act (g : Gal(PadicAlgCl ℓ/ℚ_[ℓ])) (y : ℂ_[ℓ]) := cyclo g ^ n * completedAction g y
  have mul (g u y) : act (g * u) y = act g (act u y) := by
    have fixed : completedAction g (cyclo u) = cyclo u := (completedAction g).commutes _
    have comp : completedAction (g * u) y = completedAction g (completedAction u y) := mul_smul g u y
    simp only [act, map_mul, map_zpow₀, fixed, comp, cyclo_mul, mul_zpow, mul_assoc]
  have const : IsLocallyConstant (act · z) := (IsLocallyConstant.iff_eventually_eq _).2 fun g => by
    rw [← map_mul_left_nhds_one g, eventually_map]
    exact near.mono fun u eq => (mul g u z).trans (congrArg (act g) eq)
  obtain ⟨O, hO⟩ := const.range_finite.exists_finset
  have inj (g) : Function.Injective (act g) :=
    (mul_right_injective₀ (zpow_ne_zero n (cyclo_ne_zero g))).comp (completedAction g).toRingHom.injective
  have image (g) : O.image (act g) = O := Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun y mem => by
    obtain ⟨u, rfl⟩ := (hO y).1 mem
    exact (hO _).2 ⟨g * u, mul g u z⟩) (Finset.card_image_of_injective O (inj g)).ge
  have card : (O.card : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem ((hO _).2 ⟨1, rfl⟩))
  by_contra zero
  refine Finset.prod_ne_zero_iff.2 (fun y mem => ?_) (NonnegWeightExamples.tate e (mul_ne_zero zero card) (∏ y ∈ O, y) fun g => ?_)
  · obtain ⟨u, rfl⟩ := (hO y).1 mem
    exact mul_ne_zero (zpow_ne_zero n (cyclo_ne_zero u)) ((_root_.map_ne_zero _).2 ne)
  · conv_rhs => rw [← image g.1, Finset.prod_image (inj g.1).injOn]
    rw [map_zpow₀, ← cyclo_eq (DeRhamExamples.restrict_spec e g), Finset.prod_mul_distrib, Finset.prod_const, map_prod, _root_.zpow_mul, zpow_natCast]

variable (ρ e) in
def weightVectors (n : ℤ) : Set (Fin r → ℂ_[ℓ]) :=
  {v | ∀ᶠ g : Gal(PadicAlgCl ℓ/ℚ_[ℓ]) in 𝓝 1, ∀ σ : Gal(AlgebraicClosure F/F), (∀ y, e (σ y) = g (e y)) →
    cyclo g ^ n • ((ρ σ).val.map (algebraMap _ ℂ_[ℓ]) *ᵥ fun i => completedAction g (v i)) = v}

theorem repr_semilinear {k C : Type} [Field k] [Field C] [Algebra k C] (x : Module.Basis (Fin r) C (Fin r → C)) (τ : C →ₐ[k] C)
    {M : Matrix (Fin r) (Fin r) C} {c : Fin r → C} (eq : ∀ j, M *ᵥ (fun i => τ (x j i)) = c j • x j) {d : C} {v : Fin r → C}
    (fixed : d • (M *ᵥ fun i => τ (v i)) = v) (j) : d * c j * τ (x.repr v j) = x.repr v j := by
  have sum : (fun i => τ (v i)) = ∑ j, τ (x.repr v j) • fun i => τ (x j i) := by
    ext i
    conv_lhs => rw [← x.sum_repr v]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  simp only [sum, mulVec_sum, mulVec_smul, eq, Finset.smul_sum, smul_smul] at fixed
  conv_rhs => rw [← fixed, x.repr_sum_self]
  ring

end FontaineMazurTheory.Checks.SerreFactorWeights
