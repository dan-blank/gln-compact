import GaussianModel.TensorProducts.Zeros.EulerProduct
import GaussianModel.TensorProducts.Zeros.CharactersAndTwists

noncomputable section
namespace GaussianTensorProducts.Zeros
open Filter Finset Statement
open scoped ComplexConjugate

variable {a : Primes → ℂ} {q : ℕ}

def Datum.conjugate (D : Datum q) : Datum q :=
  { D with
    dense i := conj (D.dense i)
    sparse i := conj (D.sparse i)
    dense_roots z e := by simpa using D.dense_roots (conj z) (by simpa using congrArg conj e)
    sparse_roots z e := by simpa using D.sparse_roots (conj z) (by simpa using congrArg conj e) }

theorem Datum.Small.conjugate {D : Datum q} {a : ℕ → ℂ} {M t y θ θ'} : D.Small (conj a) M t y θ θ' → D.conjugate.Small a M t y θ θ'
  | ⟨b, l, e, h⟩ => ⟨conj b, by simpa, fun p x y => by simp [e p x y, -Complex.natCast_log], by
    rw [← Complex.norm_conj]; simpa only [Datum.conjugate, crossing, map_sum, map_mul, Complex.conj_tsum, Complex.conj_ofReal, Pi.conj_apply, Complex.conj_conj]⟩

theorem Holds.exists_traces {E} (H : Holds E) (c : ∀ a q, E (conj a) q → E a q) (h : a ∈ Subsemigroup.closure forms) :
    ∃ b A, b =ᶠ[cofinite] a ∧ (∀ p, ‖(b ∘ place) p‖ ≤ A) ∧ {q : ℕ | q.Prime ∧ E (b ∘ place) q}.Nontrivial := by
  obtain ⟨I, _, _, f, two, e⟩ := Zeros.exists_traces h
  obtain ⟨A, l⟩ := exists_bound (algebra.prod_mem (t := univ) fun i _ => trace_mem (f i).2)
  refine ⟨_, A, e, fun p => by simpa using l (place p), ?_⟩
  obtain ⟨_, rfl | rfl, h⟩ := H I _ (f · |>.2) two
  exacts [h, h.mono fun _ => .imp_right (c _ _)]

theorem WeakGeometry.continues (H : WeakGeometry) (h : a ∈ algebra) : a ∘ place ∈ continues :=
  algebra_le (V := Zeros.continues.comap (.funLeft ℂ ℂ place))
    (fun _ m => let ⟨_, l⟩ := exists_bound (char_mem m); continues_of_regular (fun _ => l _) (regular_of_character m)) (fun _ m =>
    let ⟨_, _, e, l, h⟩ := Holds.exists_traces H (fun _ _ ⟨D, h⟩ => ⟨D.conjugate, fun ε e y θ θ' => (h ε e y θ θ').mono fun _ => .conjugate⟩) m
    continues_congr (continues_of_weak l h) e) h

variable {k : ℕ} {n : Fin k → ℕ}

theorem prod_mem_algebra {a : Fin k → Primes → ℂ} (h : ∀ i, a i ∈ algebra) : (fun p => ∏ i, a i p) ∈ algebra := prod_fn univ a ▸ algebra.prod_mem fun i _ => h i

theorem WeakGeometry.riemannHypothesis (H : WeakGeometry) : GaussianTensorProducts.Statement.RiemannHypothesis := fun k n f =>
  (fun h => ⟨h, h.hasNoZeros⟩ : IsRiemann _ _ → _) <| isRiemann_of_continues (Set.finite_iUnion fun i => (f i).S.finite_toSet)
    (fun p o j => by simp [fun i => norm_satake (f i) fun m => o (Set.mem_iUnion_of_mem i m)])
    (by simpa only [Function.comp_def, Fintype.prod_sum] using H.continues (prod_mem_algebra fun i => trace_mem (f i)))

end GaussianTensorProducts.Zeros
