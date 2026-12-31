import ArtinConjecture.SolubleLayers.FittingIdeals.Layers.ResidualRank

set_option linter.unusedSectionVars false

noncomputable section
namespace ArtinSoluble.R
open Bundle Setting Layer Charts Matrix

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {B : D.Layer} {Q : Finset D.Probe}

namespace Relabel
variable (j : Relabel D) {M M' : Type} [AddCommGroup M] [AddCommGroup M'] (i : D.Probe → D.Probe ⊕ D.Probe)

def un₁ (y : B.Places Q → M) (q : D.Probe) (g : D.GK) : M :=
  if h : q ∈ Q then j.sgn (i q) • y (⟨q, h⟩, (j.fibre B (i q)).symm (B.toGal g)) else 0

def un (y : B.Places Q ⊕ B.Places Q → M) : D.Probe ⊕ D.Probe → D.GK → M :=
  Sum.elim (j.un₁ .inl (y ∘ .inl)) (j.un₁ .inr (y ∘ .inr))

theorem isFn_un₁ (y : B.Places Q → M) : IsFn B.sub Q (j.un₁ i y) :=
  ⟨fun _ h _ => dif_neg h, fun q g n hn => by simp [un₁, (B.toGal_eq_one).2 hn]⟩

theorem isFn_inverse (y : B.Places Q ⊕ B.Places Q → M) : IsFn B.sub (Q.disjSum Q) (j.un y) := by
  constructor
  · rintro (q | q) h g <;> exact dif_neg (by simpa using h)
  · rintro (q | q) <;> exact (j.isFn_un₁ _ _).inv q

theorem fn_un₁ (y : B.Places Q → M) (w : B.Places Q) :
    j.sgn (i w.1) • j.un₁ i y w.1 (j.pw (B.lift w.2) * j.shift (i w.1)) = y w := by
  rw [un₁, dif_pos w.1.2, ← fibre_toGal, smul_smul, Int.units_mul_self]; simp

theorem un₁_fn {v : D.Probe → D.GK → M} (h : IsFn B.sub Q v) :
    j.un₁ i (fun w : B.Places Q => j.sgn (i w.1) • v w.1 (j.pw (B.lift w.2) * j.shift (i w.1))) = v := by
  funext q g
  rw [un₁]; split_ifs with hq
  · rw [smul_smul, Int.units_mul_self, one_smul]
    exact h.congr_gal _ (by rw [← fibre_toGal]; simp)
  · exact (h.supp q hq g).symm

theorem fn_inverse (y : B.Places Q ⊕ B.Places Q → M) : B.toFin Q (j.fn (j.un y)) = y := by
  ext (w | w)
  exacts [j.fn_un₁ .inl (y ∘ .inl) w, j.fn_un₁ .inr (y ∘ .inr) w]

theorem inverse_fn {v : D.Probe ⊕ D.Probe → D.GK → M} (h : IsFn B.sub (Q.disjSum Q) v) : j.un (B.toFin Q (j.fn v)) = v := by
  funext k; rcases k with q | q
  · exact congrFun (j.un₁_fn .inl (B := B) (Q := Q) (v := v ∘ .inl) ⟨fun q hq => h.supp _ (by simpa), fun _ => h.inv _⟩) q
  · exact congrFun (j.un₁_fn .inr (B := B) (Q := Q) (v := v ∘ .inr) ⟨fun q hq => h.supp _ (by simpa), fun _ => h.inv _⟩) q

theorem inverse_injective : Function.Injective (j.un (B := B) (Q := Q) (M := M)) :=
  Function.LeftInverse.injective (g := fun v => B.toFin Q (j.fn v)) j.fn_inverse

variable {F : Type} [FunLike F M M'] [AddMonoidHomClass F M M']

theorem push_un₁ (φ : F) (y : B.Places Q → M) : Bundle.push φ (j.un₁ i y) = j.un₁ i (φ ∘ y) := by
  ext q g; by_cases h : q ∈ Q <;> simp [un₁, h, Units.smul_def]

theorem push_inverse (φ : F) (y : B.Places Q ⊕ B.Places Q → M) : Bundle.push φ (j.un y) = j.un (φ ∘ y) := by
  funext k; rcases k with q | q <;> exact congrFun (j.push_un₁ _ φ _) q

variable (B Q M) (S : Type) [Semiring S] [Module S M]

def jInverseLinearSummand : (B.Places Q → M) →ₗ[S] D.Probe → D.GK → M where
  toFun := j.un₁ i
  map_add' a b := by ext q g; by_cases h : q ∈ Q <;> simp [un₁, h]
  map_smul' s a := (j.push_un₁ i (DistribSMul.toAddMonoidHom M s) a).symm

def jInverseLinear : (B.Places Q ⊕ B.Places Q → M) →ₗ[S] D.Probe ⊕ D.Probe → D.GK → M where
  toFun := j.un
  map_add' a b := by ext (q | q) g <;> by_cases h : q ∈ Q <;> simp [un, un₁, h]
  map_smul' s a := (j.push_inverse (DistribSMul.toAddMonoidHom M s) a).symm

variable {B Q} in
theorem equiv_un {R : Type} [CommRing R] (y : B.Places Q ⊕ B.Places Q → R) : j.equiv B Q R (B.toFin Q (j.un y)) = y := by
  ext (w | w) <;> simp [un, un₁, smul_smul]

end Relabel

end ArtinSoluble.R
