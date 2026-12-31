import GaussianModel.QuaternionForms.ModularCurves.Kummer.Rationality
import GaussianModel.QuaternionForms.ModularCurves.Defs
import GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace QuaternionForms.Modular
open HahnSeries CongruenceSubgroup Finset IsLocalRing
open scoped MatrixGroups NNReal

open IntermediateField in
private theorem exists_equiv {K : Type} [Field K] [Algebra K ℂ] {z w : ℂ} (t : Transcendental K z) (t' : Transcendental K w) (e : K⟮w⟯ = K⟮z⟯) :
    ∃ i : K⟮z⟯ ≃+* K⟮z⟯, i (AdjoinSimple.gen K z) = w :=
  ⟨((RatFunc.algEquivOfTranscendental z t).symm.trans ((RatFunc.algEquivOfTranscendental w t').trans (equivOfEq e))).toRingEquiv, by simp⟩

open IntermediateField in
theorem algebraic_of_finite {z : ℂ} (h : (Set.range fun σ : ℂ ≃+* ℂ => σ z).Finite) : IsAlgebraic ℚ z := by
  by_contra t
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => z + n) (fun _ _ => by simp) (fun n => ?_) h
  have t' : Transcendental ℚ (z + n) := fun a => t (by simpa using a.sub (isAlgebraic_natCast n))
  have e : ℚ⟮z + n⟯ = ℚ⟮z⟯ := le_antisymm (adjoin_simple_le_iff.2 (add_mem (mem_adjoin_simple_self _ _) (_root_.natCast_mem _ n)))
    (adjoin_simple_le_iff.2 (by simpa using sub_mem (mem_adjoin_simple_self ℚ (z + n)) (_root_.natCast_mem _ n)))
  obtain ⟨i, k⟩ := exists_equiv t t' e
  exact (GaussianFoundations.SlidingFunctions.Relations.exists_extension ℚ⟮z⟯.toSubfield i).imp fun τ h => (h (AdjoinSimple.gen ℚ z)).trans k

variable (v : Valuation ℂ ℝ≥0)

def Res (z : ℂ) (x : ResidueField v.valuationSubring) : Prop := ∃ y : v.valuationSubring, y = z ∧ residue _ y = x

def Red (F : Ser) (G : HahnSeries ℚ (ResidueField v.valuationSubring)) : Prop := ∀ α, Res v (F.coeff α) (G.coeff α)

variable {v} {z z' : ℂ} {x x' : ResidueField v.valuationSubring} {F F' : Ser} {G G' : HahnSeries ℚ (ResidueField v.valuationSubring)}

theorem Res.add (h : Res v z x) (k : Res v z' x') : Res v (z + z') (x + x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a + b, rfl, rfl⟩

theorem Res.sub (h : Res v z x) (k : Res v z' x') : Res v (z - z') (x - x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a - b, rfl, rfl⟩

theorem Res.mul (h : Res v z x) (k : Res v z' x') : Res v (z * z') (x * x') := by
  obtain ⟨a, rfl, rfl⟩ := h; obtain ⟨b, rfl, rfl⟩ := k; exact ⟨a * b, rfl, rfl⟩

theorem Res.pow (h : Res v z x) (n : ℕ) : Res v (z ^ n) (x ^ n) := by obtain ⟨a, rfl, rfl⟩ := h; exact ⟨a ^ n, rfl, rfl⟩

theorem Red.mul (h : Red v F G) (k : Red v F' G') : Red v (F * F') (G * G') := by
  have lift {F G} (h : Red v F G) : ∃ H, mapCoeff v.valuationSubring.subtype H = F ∧ mapCoeff (residue _) H = G := by
    choose y a b using h
    exact ⟨⟨y, F.isPWO_support.mono fun α n e => n (Subtype.ext ((a α).trans e))⟩, HahnSeries.ext (funext a), HahnSeries.ext (funext b)⟩
  obtain ⟨a, rfl, rfl⟩ := lift h; obtain ⟨b, rfl, rfl⟩ := lift k
  rw [← map_mul, ← map_mul]; exact fun α => ⟨_, rfl, rfl⟩

theorem Red.prod {n : ℕ} {F : Fin n → Ser} (h : ∀ i, Red v (F i) G) (k : Red v F' G') : Red v (F' * ∏ i, F i) (G' * G ^ n) := by
  induction n with
  | zero => simpa
  | succ n ih => rw [Fin.prod_univ_castSucc, pow_succ, ← mul_assoc, ← mul_assoc]; exact (ih fun _ => h _).mul (h _)

variable {N m p : ℕ} [NeZero N] {χ χ₁ χ₂ : Gamma0 N → ℂ} {w w₁ : Fn} {σ : ℂ →+* ℂ} (u : v (6 * (m * N) : ℕ) = 1) (e : χ ^ m = 1)
include u e

end QuaternionForms.Modular
