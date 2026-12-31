import Motives.AbelianVarieties.Shtukas.Basic.Places
import Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Motives.AbelianVarieties.Shtukas.Galois.Frobenius

noncomputable section
namespace ShtukaTheory
open MeasureTheory Filter Topology Index
open scoped ENNReal

theorem Spot.isFrob (v : Spot) (h : v.p.Prime) : v.pri.IsFrob v.frob :=
  (AlgebraicPrime.isFrob_frob (by rwa [AlgebraicPrime.base_p (.inr h)])).conj v.g

namespace HeightedPlaceSystem
variable (W : HeightedPlaceSystem)

variable {I : Index} {H H' : I → Subgroup GalQ} {v : I → Spot} {p : I → ℕ} {w w' : I → Weight} {n : ℕ}
  {P : (I → W.Place) → Prop} {q : I → W.Place → Prop}

theorem nearly_char (p : I → ℕ) : ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, W.char (ω i) = p i :=
  nearly_of_ae (p := fun i ω => W.char ω = p i) (.of_forall fun _ => W.ae_above _)

theorem nearly_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (v : I → Spot) :
    ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), ∀ᶠ i in I.𝒰, W.char (ω i) = (v i).p ∧ W.mover (v i) (ω i) ∈ H i :=
  nearly_of_ae (p := fun i ω => W.char ω = (v i).p ∧ W.mover (v i) ω ∈ H i) (o.mono fun _ o => W.ae_anchored o _)

theorem nearly_marked (w : I → Weight) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, (w i).d (W.pri (ω i)) ≠ 0 :=
  nearly_of_ae (p := fun i ω => (w i).d (W.pri ω) ≠ 0) (.of_forall fun _ => W.ae_weighted _)

theorem tendsto_prime_weighted (w : I → Weight) :
    Tendsto (fun ω i => W.pri (ω i)) (I.nearly fun i => W.weighted (w i)) (I.nearly fun i => (w i).law) :=
  tendsto_nearly_of_preserving (g := fun _ => W.pri) (.of_forall fun _ => W.measurePreserving_prime_weighted _)

theorem tendsto_prime_above (h : ∀ᶠ i in I.𝒰, p i = 0 ∨ (p i).Prime) :
    Tendsto (fun ω i => W.pri (ω i)) (I.nearly fun i => W.above (p i)) (I.nearly fun i => AlgebraicPrime.lawAt (p i)) :=
  tendsto_nearly_of_preserving (g := fun _ => W.pri) (h.mono fun _ => W.measurePreserving_prime_above)

theorem often_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (hp : ∀ᶠ i in I.𝒰, (v i).p.Prime)
    (h : ∀ᶠ ω in I.nearly fun i => W.anchored (H i) (v i), P ω) : I.Often (fun i => W.anchored (H i) (v i)) P :=
  .of_nearly one_pos (by filter_upwards [o, hp] with i o e; have := W.isProbability_anchored o (.inr e); simp) h

theorem neBot_anchored (o : ∀ᶠ i in I.𝒰, IsOpen (H i : Set GalQ)) (hp : ∀ᶠ i in I.𝒰, (v i).p.Prime) :
    (I.nearly fun i => W.anchored (H i) (v i)).NeBot :=
  (W.often_anchored o hp (eventually_true _)).neBot

theorem nearly_anchored_le_above (b : ∀ᶠ i in I.𝒰, (H i).index ≤ n) (v : I → Spot) :
    (I.nearly fun i => W.anchored (H i) (v i)) ≤ I.nearly fun i => W.above (v i).p :=
  nearly_mono (ENNReal.natCast_ne_top n) <| b.mono fun i b A =>
    (W.anchored_le_above (H i) (v i) A).trans (mul_le_mul_left (Nat.cast_le.2 b) (W.above (v i).p A))

theorem nearly_weighted_of_above {S : I → Finset ℕ} {c : I → ℕ → ℝ} {C : ℝ}
    (sum : ∀ᶠ i in I.𝒰, (∀ p ∈ S i, 0 ≤ c i p) ∧ ∑ p ∈ S i, c i p ≤ C)
    (le : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → v.p ∈ S i ∧ (w i).d v ≤ c i v.p)
    (h : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ S i) → ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ᶠ i in I.𝒰, q i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, q i (ω i) :=
  nearly_mixture (ν := fun _ => W.above) (s := S) (w := fun i p => .ofReal (c i p)) (C := .ofReal C) ENNReal.ofReal_ne_top
    (sum.mono fun _ s => (ENNReal.ofReal_sum_of_nonneg s.1).ge.trans (ENNReal.ofReal_le_ofReal s.2))
    (le.mono fun _ => W.weighted_le_sum) h

theorem nearly_weighted_of_above_pos {q : ℝ → I → W.Place → Prop} {S : I → Finset ℕ} {c : I → ℕ → ℝ} {C : ℝ}
    (mono : ∀ ε ε' i ω, 0 < ε → ε ≤ ε' → q ε i ω → q ε' i ω)
    (sum : ∀ᶠ i in I.𝒰, (∀ p ∈ S i, 0 ≤ c i p) ∧ ∑ p ∈ S i, c i p ≤ C)
    (le : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → v.p ∈ S i ∧ (w i).d v ≤ c i v.p)
    (h : ∀ p : I → ℕ, (∀ᶠ i in I.𝒰, p i ∈ S i) →
      ∀ᶠ ω in I.nearly fun i => W.above (p i), ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i)) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ ε > 0, ∀ᶠ i in I.𝒰, q ε i (ω i) :=
  nearly_forall_gt (fun _ _ _ a b e => e.mono fun _ => mono _ _ _ _ a b) fun ε hε =>
    W.nearly_weighted_of_above (q := q ε) sum le fun p hp => (h p hp).mono fun _ e => e ε hε

end HeightedPlaceSystem
end ShtukaTheory
