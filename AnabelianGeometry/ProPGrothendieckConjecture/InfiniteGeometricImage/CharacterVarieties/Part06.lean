import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.LinearCombinations
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.CocyclesWithGivenValues

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime]
section
variable {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {D : DerivationFamily p h}
theorem jt_single_one (l f) : jt ev D l (.single f 1) = ev (l.foldr (D ·) f) := by simp [jt]
theorem foldr_derivation_add (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) (f g) : l.foldr (D ·) (f + g) = l.foldr (D ·) f + l.foldr (D ·) g := l.rec rfl fun x l i => by simp [i]
theorem foldr_derivation_zero (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : l.foldr (D ·) 0 = 0 := l.rec rfl fun x l i => by simp [i]
theorem continuous_foldr_of_dr (d : IsInvariantDerivation D) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : Continuous fun f => l.foldr (D ·) f := l.rec continuous_id fun x _ i => (d x).1.comp i
theorem foldr_derivation_mul_sub_mem_ideal_span (u f : padicIntMvPowerSeries p h) (l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))) : l.foldr (D ·) (u * f) - u * l.foldr (D ·) f ∈ Ideal.span {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = l'.foldr (D ·) f} := by
  induction l with
  | nil => simp
  | cons x l i =>
  have k : ∀ r ∈ Ideal.span {g | ∃ l', l' ⊆ l ∧ l'.length < l.length ∧ g = l'.foldr (D ·) f}, ∀ I, I = Ideal.span {g | ∃ l', l' ⊆ x :: l ∧ l'.length < (x :: l).length ∧ g = l'.foldr (D ·) f} → r ∈ I ∧ D x r ∈ I := fun r m I e => by
    induction m using span_induction with
    | mem r m => obtain ⟨l', a, b, rfl⟩ := m; exact e ▸ ⟨subset_span ⟨l', List.subset_cons_of_subset _ a, b.trans (Nat.lt_succ_self _), rfl⟩, subset_span ⟨x :: l', List.cons_subset_cons _ a, Nat.succ_lt_succ b, rfl⟩⟩
    | zero => simp
    | add _ _ _ _ a b => rw [map_add]; exact ⟨I.add_mem a.1 b.1, I.add_mem a.2 b.2⟩
    | smul c _ _ a => rw [smul_eq_mul, Derivation.leibniz]; exact ⟨I.mul_mem_left _ a.1, I.add_mem (I.mul_mem_left _ a.2) (I.mul_mem_right _ a.1)⟩
  have := Ideal.add_mem _ (k _ i _ rfl).2 (Ideal.mul_mem_right (D x u) _ (subset_span ⟨l, List.subset_cons_self _ _, Nat.lt_succ_self _, rfl⟩))
  convert this using 1
  simp only [List.foldr_cons, map_sub, Derivation.leibniz, smul_eq_mul]; ring
theorem ev_foldr_mul_of_shorter_eq_zero (u : padicIntMvPowerSeries p h) {f} {l : List (Dual ℤ_[p] (Fin h → ℤ_[p]))} (z : ∀ l', l' ⊆ l → l'.length < l.length → ev (l'.foldr (D ·) f) = 0) : ev (l.foldr (D ·) (u * f)) = ev u * ev (l.foldr (D ·) f) := by
  rw [← map_mul, ← sub_eq_zero, ← map_sub]
  exact (Ideal.span_le (I := RingHom.ker ev)).2 (by rintro _ ⟨l', a, b, rfl⟩; exact z l' a b) (foldr_derivation_mul_sub_mem_ideal_span (D := D) u f l)
end
variable {G : Type} [Group G] [TopologicalSpace G] {U : Subgroup G} {X : LayerWithAutomorphism p U} {δ : (Fin (X.r + 1) → U) → padicIntMvPowerSeries p X.h} {c : padicIntMvPowerSeries p X.h} {ev : padicIntMvPowerSeries p X.h →+* ℂ_[p]}
end ProPGrothendieck.CharacterVariety
