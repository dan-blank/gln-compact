module
public import AbcConjecture.NumberFields.UniformInequality.ExplicitBounds
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.AuxiliaryPolynomial
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import AbcConjecture.NumberFields.Vojta.Cover.RootJets

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Loc.Sized
open Polynomial AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.V.Cover

def RootJetsAt (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, InSpan p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    InSpan p K n x c (WittVector.teichmuller p (θ.coeff 0)) → InSpan p K n x c (WittVector.teichmuller p u) →
    InSpan p K n x c' θ

theorem rootJets_at (hs : SpanLaws) (G c n : ℕ) : RootJetsAt G c n (rootBound G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg hroot hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, mulS, -, int, addneg, mulI, -⟩ := hs p K n η S x
  have inMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → InSpan p K n x a z → InSpan p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have zeroIn : ∀ a : ℕ, InSpan p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have powIn : ∀ {a : ℕ} {z : WittVector p S}, InSpan p K n x a z → ∀ m : ℕ,
      InSpan p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have powJ : ∀ {a : ℝ} {y : S}, y ∈ jetSpan p K n x a → ∀ m : ℕ, y ^ m ∈ jetSpan p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact mulS _ _ _ _ ih hy
  have sumIn : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, InSpan p K n x C (f k)) →
      InSpan p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (InSpan p K n x C) (fun a b ha hb => (addneg C a b ha hb).1) (zeroIn C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ jetSpan p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := powJ h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ jetSpan p K n x (rootBound G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show rootBound G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hθ' : InSpan p K n x (rootBound G c i) (lowPart θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [lowPart, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [lowPart, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hev : InSpan p K n x (c + G * rootBound G c i : ℕ) (g.eval (lowPart θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine sumIn _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact inMono (by gcongr) (mulI _ _ _ _ (hg k) (powIn hθ' k))
      have hid := coeff_eval_lowPart (j := i + 1) g θ (by omega)
      rw [hroot] at hid
      simp only [WittVector.zero_coeff] at hid
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hθj : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (lowPart θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hid.symm - θ.coeff (i + 1) * hD
      rw [hθj]
      refine Submodule.neg_mem _ ?_
      have hm := mulS _ _ _ _ (hu0 (i + 1) hj) (hev (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * rootBound G c i) ≤ rootBound G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * rootBound G c i
        nlinarith [Nat.zero_le (rootBound G c i)]
      calc _ = ((c + (c + G * rootBound G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast rootBound_mono G c hj.le) (main j hj)

end AbcNumberFields.SharpDiscriminant.Loc.Sized
