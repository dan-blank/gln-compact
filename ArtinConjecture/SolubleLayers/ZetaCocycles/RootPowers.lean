import ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange

namespace ArtinSoluble.Z

open Polynomial

variable {k A R n : Type} [Field k] [CommRing A] [CommRing R] [Fintype n] [DecidableEq n] {f : ℕ} {P Q P' Q' : A[X]}

theorem det_aeval [IsAlgClosed k] (M : Matrix n n k) (P : k[X]) :
    (aeval M P).det = (M.charpoly.roots.map fun a => P.eval a).prod := by
  have s := IsAlgClosed.splits M.charpoly
  have c : M.charpoly.roots.card = Fintype.card n := by rw [← s.natDegree_eq_card_roots]; simp
  induction IsAlgClosed.splits P using Submonoid.closure_induction with
  | mem P h =>
    rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · simp [Algebra.algebraMap_eq_smul_one, c]
    · rw [show aeval M (X + C a) = -(Matrix.scalar n (-a) - M) by
        rw [map_neg, neg_sub, sub_neg_eq_add, map_add, aeval_X, aeval_C]; rfl,
        Matrix.det_neg, ← Matrix.eval_charpoly, s.eval_eq_prod_roots_of_monic M.charpoly_monic, ← c,
        ← Multiset.card_map (-a - ·), ← Multiset.prod_map_neg, Multiset.map_map]
      simp
  | one => simp
  | mul P Q _ _ a b => simp [a, b]

theorem charpolyRev_pow [IsAlgClosed k] (j : R →+* k) (M : Matrix n n R) (f : ℕ) :
    (M ^ f).charpolyRev.map j = ofRoots ((M.map j).charpoly.roots.map (· ^ f)) := Polynomial.funext fun t => by
  refine Eq.trans ?_ ((det_aeval (M.map j) (1 - t • X ^ f)).trans (by simp [ofRoots, eval_multiset_prod, mul_comm t]))
  rw [eval_map, ← coe_eval₂RingHom, Matrix.charpolyRev, RingHom.map_det]
  congr 1
  simp only [map_sub, map_one, map_smul, aeval_X_pow, ← Matrix.map_pow M j]
  congr 1; ext; simp [mul_comm t]

variable [IsDomain A]

variable (A) in
theorem exists_algClosed : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (j : A →+* k), Function.Injective j :=
  ⟨AlgebraicClosure (FractionRing A), inferInstance, inferInstance, (algebraMap (FractionRing A) _).comp (algebraMap A _),
    (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)⟩

end ArtinSoluble.Z
