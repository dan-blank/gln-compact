import Mathlib
import ZilberPink.ModularCurvesEffective.Khovanskii.ChainLinear
import ZilberPink.Khovanskii.IndexedPointStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularCurvesEffective.K.KhovanskiiModularChain

open Metric Set Module KhovanskiiArcs ChainPolynomialPullback ChainPolynomialAlgebra ChainPolynomialLift KhovanskiiBound

variable {ι : Type}

def DL (L : List (Fn ι)) : KhovanskiiChain (ι → ℝ) := ⟨univ, range (fun (i : ι) (x : ι → ℝ) => x i) ∪ {f | f ∈ L}⟩

theorem one_W (L : List (Fn ι)) : (1 : Fn ι) ∈ W L := Submodule.subset_span (Or.inl (Or.inl rfl))

theorem W_mono (L : List (Fn ι)) {d e : ℕ} (h : d ≤ e) {f : Fn ι} (hf : f ∈ W L ^ d) : f ∈ W L ^ e := by
  induction e, h using Nat.le_induction with
  | base => exact hf
  | succ e _ ih => rw [pow_succ, ← mul_one f]; exact Submodule.mul_mem_mul ih (one_W L)

theorem W_of_pol {L : List (Fn ι)} {d : ℕ} {f : Fn ι} (h : Pol (DL L) d f) : f ∈ W L ^ d := by
  induction h with
  | const c => rw [pow_zero]; exact Submodule.mem_one.2 ⟨c, rfl⟩
  | gen hg =>
    rw [pow_one]
    exact Submodule.subset_span (hg.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  | add _ _ h1 h2 => exact Submodule.add_mem _ h1 h2
  | mul _ _ h1 h2 => rw [pow_add]; exact Submodule.mul_mem_mul h1 h2
  | mono hle _ h1 => exact W_mono L hle h1
  | congr he _ h1 => rwa [funext fun x => he x (mem_univ x)]

theorem pol_of_W {L : List (Fn ι)} (d : ℕ) : ∀ f ∈ W L ^ d, Pol (DL L) d f := by
  have h1 : ∀ f ∈ W L, Pol (DL L) 1 f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      rcases hf with (rfl | hf) | hf
      exacts [.mono (by omega) (.const 1), .gen (Or.inl hf), .gen (Or.inr hf)]
    | zero => exact .mono (by omega) (.const 0)
    | add _ _ _ _ a b => exact .add a b
    | smul c _ _ a => exact chainPolynomial_const_mul a c
  induction d with
  | zero =>
    intro f hf
    rw [pow_zero] at hf
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hf
    exact .const c
  | succ d ih =>
    intro f hf
    rw [pow_succ] at hf
    exact Submodule.mul_induction_on hf (fun m hm n hn => .mul (ih m hm) (h1 n hn)) fun _ _ a b => .add a b

variable [Fintype ι] [DecidableEq ι]

theorem tw_eq (k x : ℕ) : KhovanskiiBound.tw k x = ModularCurvesEffective.exponentialTower k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ModularCurvesEffective.tw_succ, ← ih]; rfl

end ModularCurvesEffective.K.KhovanskiiModularChain
