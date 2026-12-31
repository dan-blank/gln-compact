import GaussianModel.Foundations.Laurent.Clifford.LocalEstimates

namespace GaussianFoundations.Laurent.Clifford
open GaussianFoundations.Lie Mean
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] {j : Irrep G → ℂ}

noncomputable def Rule.const : Rule j := ⟨0, default, 0, by simp⟩

noncomputable def Rule.half : Rule j := ⟨2⁻¹, default, 0, fun a _ s => by simp; linarith⟩

def OccursInfinitelyOften (k : ℕ → ℕ) (r : ℕ → Rule j) (q : Rule j) : Prop := ∀ i N, ∃ m ≥ N, k m = i ∧ r m = q

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [IsLie G]

structure Full (k : ℕ → ℕ) (r : ℕ → Rule j) {Ω : Type} (M : Mean Ω) (a : ℕ → Ω → ℝ) (ℓ : ℕ → Ω → G) : Prop extends Law k r M a ℓ where
  centre : Subgroup.center G = ⊥
  const : OccursInfinitelyOften k r .const
  half : OccursInfinitelyOften k r .half
  spans (X : Alg G) : (∀ q, OccursInfinitelyOften k r q → q.form (diff q.rep.hom X) = 0) → X = 0

namespace Full
variable {k : ℕ → ℕ} {r : ℕ → Rule j} {Ω : Type} {M : Mean Ω} {a : ℕ → Ω → ℝ} {ℓ : ℕ → Ω → G} (F : Full k r M a ℓ) {i l : ℕ}
include F

theorem walk (ρ) (d : HasSecondFourthMomentBounds M (a i)) : Walk M (trace ρ) (j ρ) (a i) fun x => ρ.hom (ℓ i x) - 1 where
  small := F.small i
  mean := F.mean i
  momentBounds := d
  unitary x := by simp [mul_sub, sub_mul, ρ.star_eq, ← map_mul]; abel
  bounded x := norm_sub_one_le ..
  traceless := (traceless F.centre ρ).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩
  harmonic := F.harmonic ρ i

theorem product (ρ) (d : HasSecondFourthMomentBounds M (a l)) (lt : l < i) : M.Zero fun x => minus j ρ (a i x) (ℓ i x) * plus j ρ (a l x) (ℓ l x) := by
  obtain ⟨m, le, -, e⟩ := F.const 0 l
  have h : a (m + 1) = 0 := funext fun x => by rw [F.succ, e]; exact (add_zero _).trans (zero_mul _)
  have z := Zero.mul_left ((F.walk (i := m + 1) ρ (d.of_le d 0 (by simp [h]))).const h) (F.walk ρ d).two_plus
  exact (((F.pair ρ lt).sub (F.harmonic ρ i)).sub (((F.pair ρ (Nat.lt_add_one_of_le le)).sub (F.harmonic ρ (m + 1))).sub z)).congr fun x => by
    unfold minus plus; abel

end Full

structure Conjugates (j : Irrep G → ℂ) {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (e : OrthonormalBasis ι ℝ (Alg G))
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : Alg G →ₗ[ℝ] V →ₗ[ℝ] V) : Prop where
  symm (v w) : B v w = B w v
  unit : ∃ v, B v v = 1
  eq (ρ : Irrep G) (v w) : ∑ p, ∑ q, B (J (e p) v) (J (e q) w) • (diff ρ.hom (e p) * diff ρ.hom (e q)) +
    (1 + j ρ) • diff ρ.hom (∑ p, B (J (e p) v) w • e p) + j ρ • diff ρ.hom (∑ p, B v (J (e p) w) • e p) + B v w • (j ρ * (1 + j ρ)) • 1 = 0

end GaussianFoundations.Laurent.Clifford
