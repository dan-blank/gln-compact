import GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives.Induction
open Complex Filter Set
open Nat (Primes)
variable {a b : Primes → ℕ → ℂ} {s : ℂ}

def term (a : Primes → ℕ → ℂ) (s : ℂ) (q : Primes × ℕ) : ℂ := a q.1 q.2 * ((((q.1 : ℕ) : ℂ) ^ (-s)) ^ (q.2 + 1) / (q.2 + 1))

def obey : AddSubgroup (Primes → ℕ → ℂ) where
  carrier := {a | ∃ f : ℂ → ℂ, MeromorphicOn f {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re → ∃ l, HasSum (term a s) l ∧ f s = exp l) ∧
    ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s ≠ 1 → AnalyticAt ℂ f s ∧ f s ≠ 0}
  zero_mem' := ⟨fun _ => 1, .const _, fun _ _ => ⟨0, by unfold term; simp⟩, by simp [analyticAt_const]⟩
  add_mem' := fun ⟨f, m, e, r⟩ ⟨f', m', e', r'⟩ => ⟨f * f', m.mul m', fun s h =>
    have ⟨l, a, b⟩ := e s h
    have ⟨l', a', b'⟩ := e' s h
    ⟨_, (a.add a').congr_fun fun _ => add_mul .., by simp [b, b', exp_add]⟩,
    fun s a b c => ⟨(r s a b c).1.mul (r' s a b c).1, mul_ne_zero (r s a b c).2 (r' s a b c).2⟩⟩
  neg_mem' := fun ⟨f, m, e, r⟩ => ⟨f⁻¹, m.inv, fun s h =>
    have ⟨l, a, b⟩ := e s h
    ⟨_, a.neg.congr_fun fun _ => neg_mul .., by simp [b, exp_neg]⟩, fun s a b c => ⟨(r s a b c).1.inv (r s a b c).2, inv_ne_zero (r s a b c).2⟩⟩

def powers (A : Primes → Multiset ℂ) (p : Primes) (k : ℕ) : ℂ := ((A p).map (· ^ (k + 1))).sum

variable {A : Primes → Multiset ℂ} {n : ℕ}

theorem hasProd_iff {P : ℕ → Prop} [DecidablePred P] (h : ∀ p, P p → p.Prime) (A : ℕ → Multiset ℂ) {z : ℂ} :
    HasProd (fun p : {p // P p} => ((A p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod⁻¹) z ↔
      HasProd (fun p : Primes => ((if P p then A p else 0).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) z := by
  let e (p : {p // P p}) : Primes := ⟨p, h p p.2⟩
  rw [← Function.Injective.hasProd_iff (g := e) (Subtype.impEmbedding _ _ h).injective]
  · exact iff_of_eq (congrArg (HasProd · z) (funext fun p =>
      congrArg (fun A => (Multiset.map (fun z => 1 - z * (p.1 : ℂ) ^ (-s)) A).prod⁻¹) (show A p = if P p then A p else 0 by simp [p.2])))
  · exact fun p n => by simp [show ¬P p from fun m => n ⟨⟨p, m⟩, rfl⟩]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ} {g : ℕ → G} {φ : G → ℂ}

theorem bounded (c : Continuous φ) (g : ℕ → G) : ∃ C, ∀ (p : Primes) (k : ℕ), ‖φ (g p ^ (k + 1))‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun _ h _ _ => h _

open scoped Matrix.Norms.L2Operator in
theorem norm_root (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g) : ∀ z ∈ (π g).charpoly.roots, ‖z‖ ≤ 1 := fun z m => not_lt.1 fun l => by
  obtain ⟨C, le⟩ := (map_continuous π).bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨k, h⟩ := pow_unbounded_of_one_lt (C * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) l
  have := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow _ k (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m)))
  rw [norm_pow, ← map_pow] at this
  exact h.not_ge (this.trans (by gcongr; exact le _))

def Obeys (g : ℕ → G) : Prop := ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (fun (p : Primes) k => (π (g p ^ (k + 1))).trace) ∈ obey

end Induction

end GaussianFoundations.Motives
