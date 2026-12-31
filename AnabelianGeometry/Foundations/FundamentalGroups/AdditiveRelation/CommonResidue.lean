import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AdditiveRelation.PairwiseReduction
import AnabelianGeometry.Foundations.FundamentalGroups.ValueComparison.Statement

noncomputable section

namespace PadicSections
namespace G

def FrobeniusImageAtInertialPair : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ s W, IsInertialPair p th l s W → ∀ (g : HE.GK K') (N : ℕ), HE.Fr p g s N →
      (∀ x, th g x ∈ W ↔ x ∈ W) → HE.Fr p (th g) W N

def UnitAtInertialPair : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ s W, IsInertialPair p th l s W →
      W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 → s.valuation (b c) = 1

def InfiniteUnitInertialPairs : Prop :=
  InertialPairOfNontrivialImage → InertialPairUniqueUpToInertia → InertialPairEquivariant → UnitValuesOfCompatibleCharacters → WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) →
    ∀ (j : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (b : HE.Cl (RatFunc (ZMod p)) → HE.Cl K'),
    (∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, IsKummerMatchAt p th j (b c) c) →
    ∀ c ∈ HE.kSet (K := RatFunc (ZMod p)) p, ∀ c' ∈ HE.kSet (K := RatFunc (ZMod p)) p,
      {v : ValuationSubring K' | ∃ s : ValuationSubring (HE.Cl K'), s ≠ ⊤ ∧ HE.below s = v ∧
        ∃ W, W ≠ ⊤ ∧ IsInertialPair p th l s W ∧ (HE.ratFuncVariableInClosure (F := ZMod p)) ∈ W ∧ W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c) = 1 ∧
          W.valuation ((HE.ratFuncVariableInClosure (F := ZMod p)) - c') = 1}.Infinite

def IntegralCongruentToConstant : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), W ≠ ⊤ →
    ∀ x ∈ W, ∃ e ∈ HE.kSet (K := RatFunc (ZMod p)) p, W.valuation (x - e) < 1

end G
end PadicSections

namespace PadicSections
namespace G
namespace InertialPairKummerValue

variable {K : Type} [Field K] {p : ℕ}

theorem sub_mem [Fact p.Prime] [CharP (HE.Cl K) p] {x y : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p) : x - y ∈ HE.kSet (K := K) p := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a * b, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
  rw [sub_pow_char_pow, ScalingByConstants.iter hxa b, mul_comm a b, ScalingByConstants.iter hyb a]

theorem two_le_pow (hp : p.Prime) {N : ℕ} (hN : 1 ≤ N) : 2 ≤ p ^ N :=
  le_trans hp.two_le (Nat.le_self_pow (by omega) p)

theorem val_one_of_pow (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K} {n : ℕ} (hn : n ≠ 0)
    (h : u.valuation x ^ n = 1) : u.valuation x = 1 := by
  rcases lt_trichotomy (u.valuation x) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le' h1 hn))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 hn))

theorem pow_pred_eq_one {x : HE.Cl K} {q : ℕ} (hq : 1 ≤ q) (hx0 : x ≠ 0) (hx : x ^ q = x) :
    x ^ (q - 1) = 1 := by
  apply mul_right_cancel₀ hx0
  rw [← pow_succ, Nat.sub_add_cancel hq, hx, one_mul]

theorem const_val (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) (hx0 : x ≠ 0) : u.valuation x = 1 := by
  obtain ⟨N, hN, hxN⟩ := hx
  have h2 := two_le_pow hp hN
  have h1 := pow_pred_eq_one (by omega) hx0 hxN
  apply val_one_of_pow u (n := p ^ N - 1) (by omega)
  rw [← map_pow, h1, map_one]

theorem const_mem (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) {x : HE.Cl K}
    (hx : x ∈ HE.kSet (K := K) p) : x ∈ u := by
  by_cases hx0 : x = 0
  · rw [hx0]; exact u.zero_mem
  · exact (u.valuation_le_one_iff x).1 (le_of_eq (const_val hp u hx hx0))

theorem const_eq [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K))
    {x y : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hy : y ∈ HE.kSet (K := K) p)
    (h : u.valuation (x - y) < 1) : x = y := by
  by_contra hne
  have := const_val (Fact.out : p.Prime) u (sub_mem hx hy) (sub_ne_zero.2 hne)
  rw [this] at h
  exact lt_irrefl _ h

theorem fix_const (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) (g : HE.GK K) {N : ℕ}
    (hf : ∀ a : HE.Cl K, a ∈ u → u.valuation (g a - a ^ (p ^ N)) < 1)
    [Fact p.Prime] [CharP (HE.Cl K) p]
    {x : HE.Cl K} (hx : x ∈ HE.kSet (K := K) p) (hxN : x ^ (p ^ N) = x) : g x = x := by
  have hgx : g x ∈ HE.kSet (K := K) p := by
    obtain ⟨n, hn, hxn⟩ := hx
    exact ⟨n, hn, by rw [← map_pow, hxn]⟩
  apply const_eq u hgx hx
  have := hf x (const_mem hp u hx)
  rwa [hxN] at this

theorem keep_pow (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    (hk : ∀ a : HE.Cl K, g a ∈ u ↔ a ∈ u) : ∀ k : ℕ, ∀ a : HE.Cl K, (g ^ k) a ∈ u ↔ a ∈ u
  | 0 => fun a => by simp
  | k + 1 => fun a => by rw [pow_succ', AlgEquiv.mul_apply, hk, keep_pow u g hk k]

theorem fr_pow [Fact p.Prime] [CharP (HE.Cl K) p] (u : ValuationSubring (HE.Cl K)) (g : HE.GK K)
    {n : ℕ} (hF : HE.Fr p g u n) : ∀ k : ℕ, ∀ a ∈ u, u.valuation ((g ^ k) a - a ^ (p ^ (n * k))) < 1
  | 0 => fun a _ => by simp
  | k + 1 => fun a ha => by
    have hb : (g ^ k) a ∈ u := (keep_pow u g hF.2.1 k a).2 ha
    have e : (g ^ (k + 1)) a - a ^ (p ^ (n * (k + 1))) =
        (g ((g ^ k) a) - ((g ^ k) a) ^ (p ^ n)) + ((g ^ k) a - a ^ (p ^ (n * k))) ^ (p ^ n) := by
      rw [sub_pow_char_pow, ← pow_mul, ← pow_add, pow_succ', AlgEquiv.mul_apply, Nat.mul_succ]
      ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (hF.2.2 _ hb) ?_)
    rw [map_pow]
    exact pow_lt_one₀ zero_le' (fr_pow u g hF k a ha) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

theorem eval_side (hp : p.Prime) (u : ValuationSubring (HE.Cl K)) (h : HE.GK K) {N : ℕ}
    (hf : ∀ a : HE.Cl K, a ∈ u → u.valuation (h a - a ^ (p ^ N)) < 1) (hN : 1 ≤ N)
    {X ζ w : HE.Cl K} (hX : u.valuation X = 1) (hw : w ^ (p ^ N - 1) = X) (hζ : h w = ζ * w) :
    u.valuation (ζ - X) < 1 := by
  have h2 := two_le_pow hp hN
  have hwv : u.valuation w = 1 := val_one_of_pow u (n := p ^ N - 1) (by omega) (by rw [← map_pow, hw, hX])
  have hwu : w ∈ u := (u.valuation_le_one_iff w).1 (le_of_eq hwv)
  have e : h w - w ^ (p ^ N) = (ζ - X) * w := by
    have hs : w ^ (p ^ N) = w ^ (p ^ N - 1) * w := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p ^ N)]
    rw [hζ, hs, hw]
    ring
  have := hf w hwu
  rwa [e, map_mul, hwv, mul_one] at this

end InertialPairKummerValue
end G
end PadicSections
