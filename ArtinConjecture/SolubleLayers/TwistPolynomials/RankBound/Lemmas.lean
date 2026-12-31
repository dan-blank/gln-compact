import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.LinearAlgebra
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Valuations
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.RelativeGauge
import ArtinConjecture.SolubleLayers.TwistPolynomials.Minors
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs

namespace ArtinSoluble.G.TwistRankBound
open Matrix Charts

variable {K K' I J R R' : Type} [Field K] [Field K'] [CommRing R] [CommRing R'] [Fintype I] [DecidableEq I] [Fintype J]
  [DecidableEq J] {r : ℕ}

theorem inC_polys_of_rank_le {G : Pair I K} (h : (diff G).rank ≤ r) : InC r (polys G) := fun _ hf => hf K G h

theorem inC_of_spec {a : Bool × Finset I → R} {b : Bool × Finset I → R'} (h : InC r a) (s : Spec a b) : InC r b :=
  fun f hf => s f (h f hf)

variable [IsAlgClosed K] [Uncountable K] [IsAlgClosed K'] [Uncountable K'] {U : Pair I K'}

theorem exists_const (hU : IsUniv id r U) {S : Sp K K'} {G : Matrix I I K} (s : S.M G (U true)) {d : I → K}
    (hd : ∀ i, d i ≠ 0) {b : ℕ} (h : (G - gauge d G).rank ≤ b) (big : Fintype.card J + 100 * (b + 1) ≤ Fintype.card I) :
    ∃ k : J ↪ I, ∀ a b, d (k a) = d (k b) := by
  obtain ⟨Y, h1, h2⟩ := Gauge.const_of_rank (F := (⊥ : Subring K)) (H := G) (H' := G) (fun k a b n =>
    Gauge.indep_of_forall_spec (Ω := K') fun x => by
      let X := Function.extend (Prod.map a b) x 0
      have := (hU.spec (fun _ => of fun i j => X (i, j) - X (j, i)) ⟨fun _ _ _ => by simp, by simp [diff]⟩).comp
        fun t : Fin k × Fin k => (true, a t.1, b t.2)
      refine (S.spec fun t : Fin k × Fin k => s (a t.1) (b t.2)).trans ((congrArg (Spec _) (funext fun t => ?_)).mp this)
      change Function.extend (Prod.map a b) x 0 (Prod.map a b t) - Function.extend (Prod.map a b) x 0 (b t.2, a t.1) = _
      rw [(a.injective.prodMap b.injective).extend_apply,
        Function.extend_apply' _ _ _ fun ⟨u, e⟩ => n u.1 t.2 (congrArg Prod.fst e)]
      simp) hd h (by simp)
  obtain ⟨k⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := {i // i ∉ Y}) (by simp; omega)
  exact ⟨k.trans (.subtype _), fun a b => h2 _ (k a).2 _ (k b).2⟩

end ArtinSoluble.G.TwistRankBound
