import Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneRelations
import Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan
variable {n : ℕ} {a b : SymplecticIndex₂ n} {μ ν : Fin n → ℤ}
abbrev LA (n : ℕ) := AddMonoidAlgebra ℂ (Fin n → ℤ)
def xx (μ : Fin n → ℤ) : LA n := AddMonoidAlgebra.single μ 1
theorem monomial_xx_map_add (μ ν : Fin n → ℤ) : xx (μ + ν) = xx μ * xx ν := by simp [xx, AddMonoidAlgebra.single_mul_single]
theorem laurentMonomial_zero₃ : xx (0 : Fin n → ℤ) = 1 := rfl
theorem lift_laurentMonomial {B : Type} [Semiring B] [Algebra ℂ B] (f : Multiplicative (Fin n → ℤ) →* B) (μ) :
    AddMonoidAlgebra.lift ℂ B _ f (xx μ) = f (.ofAdd μ) := by simp [xx]
theorem laurentRing_induction_on_monomial {p : LA n → Prop} (h : ∀ μ, p (xx μ)) (add : ∀ x y, p x → p y → p (x + y))
    (sm : ∀ (c : ℂ) x, p x → p (c • x)) (x) : p x := AddMonoidAlgebra.induction_on x h add sm
def χ (t : Fin n → ℂˣ) : Multiplicative (Fin n → ℤ) →* ℂˣ where
  toFun μ := ∏ i, t i ^ μ.toAdd i
  map_one' := by simp
  map_mul' _ _ := by simp [_root_.zpow_add, Finset.prod_mul_distrib]
theorem ev_l (i : Fin n) : ev (.inl i) = Pi.single i 1 := funext fun j => by simp [ev, Pi.single_apply]
theorem ev_r (i : Fin n) : ev (.inr i) = -Pi.single i 1 := funext fun j => by
  simp only [ev, Pi.single_apply, Pi.neg_apply]; split_ifs <;> simp_all
theorem hom_χ (g : Multiplicative (Fin n → ℤ) →* ℂˣ) : g = χ fun i => g (.ofAdd (ev (.inl i))) :=
  MonoidHom.ext fun μ => by
    have : μ = ∏ i, Multiplicative.ofAdd (ev (.inl i)) ^ μ.toAdd i := Multiplicative.toAdd.injective (funext fun j => by
      simp [toAdd_prod, ev_l, Pi.single_apply])
    conv_lhs => rw [this, map_prod]
    simp [χ]
def so (t : Fin n → ℂˣ) : SymplecticIndex₂ n → ℂˣ := Sum.elim t fun i => (t i)⁻¹
theorem χ_single (t : Fin n → ℂˣ) (i k) : χ t (.ofAdd (Pi.single i k)) = t i ^ k := by
  simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rw [Finset.prod_eq_single i (fun j _ e => by simp [e]) (by simp), Pi.single_eq_same]
theorem χ_ev (t : Fin n → ℂˣ) (c) : χ t (.ofAdd (ev c)) = so t c := by
  cases c <;> simp [ev_l, ev_r, so, χ_single]
def laurentEval (t : Fin n → ℂˣ) : LA n →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ _ ((Units.coeHom ℂ).comp (χ t))
theorem eva_monomial_eq_character (t : Fin n → ℂˣ) (μ) : laurentEval t (xx μ) = χ t (.ofAdd μ) := lift_laurentMonomial _ _
theorem laurent_eq_zero_of_eval_eq_zero {x : LA n} (h : ∀ t, laurentEval t x = 0) : x = 0 := by
  let f : (Fin n → ℤ) → ((Fin n → ℂˣ) →* ℂ) := fun μ => ⟨⟨fun t => χ t (.ofAdd μ), by simp [χ]⟩, fun _ _ => by
    simp [χ, mul_zpow, Finset.prod_mul_distrib]⟩
  have i : Function.Injective f := fun μ ν e => funext fun j => by
    have k : ∀ μ, f μ (Pi.mulSingle j (Units.mk0 2 two_ne_zero)) = 2 ^ μ j := fun μ => by
      simp only [f, χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Finset.prod_eq_single j (fun j _ e => by simp [e]) (by simp)]; simp
    have := congrArg norm ((k μ).symm.trans (e ▸ k ν))
    exact zpow_right_injective₀ two_pos (by norm_num) (by simpa using this : (2 : ℝ) ^ μ j = 2 ^ ν j)
  have := linearIndependent_iff.1 ((linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).comp f i) x.coeff (funext fun t => by
    simpa [laurentEval, AddMonoidAlgebra.lift_apply, Finsupp.linearCombination_apply, Finsupp.sum, f] using h t)
  cases x; cases this; rfl
theorem laurent_ext_eval {x y : LA n} (h : ∀ t, laurentEval t x = laurentEval t y) : x = y :=
  sub_eq_zero.1 (laurent_eq_zero_of_eval_eq_zero fun t => by rw [map_sub, h, sub_self])
theorem hc_part {ι : Type} [Fintype ι] [DecidableEq ι] {y : ι → ℂ} (h : Function.Injective y) (k m : ℤ) (hm : 0 ≤ m)
    (e : m + 1 = Fintype.card ι + k) : hc y k = ∑ c, y c ^ m / ∏ l ∈ Finset.univ.erase c, (y c - y l) := by
  let f := (Fintype.equivFin ι).symm
  rw [hc_eq, ← completeHomogeneous_comp_equiv f, ← hc_eq, completeHomogeneous_eq_of_injective (h.comp f.injective) k m.toNat (by omega), GG]
  refine Fintype.sum_equiv f _ _ fun c => ?_
  rw [← zpow_natCast, Int.toNat_of_nonneg hm, WhittakerFunctionals.PP]
  congr 1
  exact Finset.prod_equiv f (by simp) fun _ _ => rfl
end LocalHarmonicAnalysis.CasselmanShalikaSymplectic
