import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge.Lifting
namespace ArtinSoluble.G
open Matrix Charts
set_option linter.unusedSectionVars false
variable {σ σ' ι κ R R' R'' K K' : Type} [CommRing R] [CommRing R'] [CommRing R''] [Field K] [Field K']
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {r : ℕ} {G : Pair ι K} {H : Pair ι K'} {y : σ → K} {y' : σ → K'} {a : Bool × Finset ι → K}

theorem General.of_spec (h : General r H) (s : Spec (ents G) (ents H)) (hr : (diff G).rank ≤ r) : General r G :=
  Gauge.of_spec h s hr
theorem General.le_rank (h : General r H) (s : Spec (polys G) (polys H)) : r ≤ (diff G).rank :=
  Gauge.le_rank h s
theorem General.unique (h : General r H) (s : Spec (polys G) (polys H)) {G' : Pair ι K} (hr : (diff G).rank ≤ r) (hr' : (diff G').rank ≤ r)
    (e : polys G' = polys G) : Equivalent G G' :=
  Gauge.unique h s hr hr' e
theorem General.exists_pair [IsAlgClosed K] [Uncountable K] [Finite σ] (h : General r H) (hC : InC r a) (s : Spec (Sum.elim a y) (Sum.elim (polys H) y')) :
    ∃ G : Pair ι K, polys G = a ∧ (diff G).rank ≤ r ∧ Spec (Sum.elim (ents G) y) (Sum.elim (ents H) y') :=
  Gauge.exists_pair h hC s
theorem General.exists_skew (K : Type) [Field K] [IsDomain R] [ValuationRing R] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K] [Uncountable K]
    [IsAlgClosed K'] [Uncountable K'] (h : General r H) (f : R →+* K') [IsLocalHom f] (hf : Function.Surjective f) {c : ι → ι} (hc : Function.Involutive c)
    (hH : ∀ e, IsSkew c (H e)) {a : Bool × Finset ι → R} (hC : InC r a) (fe : ∀ e (J : Finset ι), a (e, J.image c) = (-1) ^ J.card * a (e, J))
    (s : Spec (fun x => f (a x)) (polys H)) :
    ∃ G : Pair ι R, polys G = a ∧ (∀ e, IsSkew c (G e)) ∧ ((diff G).map (algebraMap R K)).rank ≤ r ∧ Spec (fun x => f (ents G x)) (ents H) :=
  Gauge.exists_skew K h f hf hc hH hC fe s

end ArtinSoluble.G
