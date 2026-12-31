import ArtinConjecture.SolubleLayers.BoundaryPoints.Tori.PrimeConditions
import ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
namespace ArtinSoluble.D
open Lines Filter
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {g : 𝔾 p} {S T Q Z : Set (Place p)} {P P' : K.toSubgroup → Prop}
  {l : K.toSubgroup → ℤ_[p]} {q : Marked p} {J : Finset (Marked p)} {w : Place p}

def IsConj.Anti (c : IsConj K g) (l : K.toSubgroup → ℤ_[p]) : Prop := ∀ x, l (c.θ x) = -l x

variable (K g) in
structure AuxSet (P : K.toSubgroup → Prop) (T Q : Set (Place p)) : Prop where
  primeSet : IsPrimeSet K Q
  conj : ∀ w, g • w ∈ Q ↔ w ∈ Q
  avoid : ∀ w ∈ Q, ∀ x : 𝔾 p, x • w ∉ T
  deep : ∀ w ∈ Q, w.IsDeep K
  degree : ∀ w ∈ Q, w.D ≤ K
  frob : ∀ w ∈ Q, ∀ φ : K.toSubgroup, w.IsFrob K φ → P φ
  onto : ∃ T', IsLevel ⊤ T' ∧ T ⊆ T' ∧ Aux.Onto K ℤ_[p] T' Q
  uniform : ∀ q : Marked p, q.IsDeep K → q.w ∉ Q → ∃ l ∈ Homs K (Q ∪ q.w.prime K), l (inK _ q.τ) = 1

namespace Tori
theorem conj_iff (c : IsConj K g) (hZ : IsStable K Z) (h : ∀ w ∈ Z, g • w ∈ Z) (w) : g • w ∈ Z ↔ w ∈ Z :=
  ⟨fun e => (hZ.smul_mem_iff c.sq).1 (by rw [mul_smul]; exact h _ e), h w⟩

end Tori
open Tori

theorem IsConj.Anti.bar {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) (hq : q.IsDeep K) :
    l (inK _ (bar g q).τ) = l (inK _ q.τ) ∧ l (inK _ (bar g q).φ) = -l (inK _ q.φ) := by
  rw [inK_of_mem hq.isTau.1.2, inK_of_mem hq.isFrob.1, ← h, ← neg_neg (l ⟨q.τ, _⟩), ← Homs.inv hl, ← h]
  exact ⟨congrArg l (inK_coe _ (c.θ (⟨q.τ, hq.isTau.1.2⟩ : K.toSubgroup)⁻¹)), congrArg l (inK_coe _ (c.θ ⟨q.φ, hq.isFrob.1⟩))⟩

theorem IsConj.Anti.of_conj {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) {y : 𝔾 p} (hy : y * g⁻¹ ∈ K) {a b : K.toSubgroup}
    (e : b.1 = y * a * y⁻¹) : l b = -l a := by
  rw [← h, ← Homs.conj hl ⟨_, hy⟩ (c.θ a)]; congr 1; ext; simp [e, mul_assoc]

theorem IsConj.Anti.sq {c : IsConj K g} (h : c.Anti l) (hl : l ∈ Homs K S) {y : 𝔾 p} (hy : y * g⁻¹ ∈ K) {a : K.toSubgroup}
    (e : a.1 = y * y) : l a = 0 := self_eq_neg.1 (h.of_conj hl hy (by rw [e]; group))

namespace AuxSet
variable (h : AuxSet K g P T Q) {ι : Type}
include h

theorem anti (hS : S ⊆ T) (hP : ∀ x, P x → P' x) : AuxSet K g P' S Q :=
  { h with avoid := fun w hw x e => h.avoid w hw x (hS e), frob := fun w hw φ e => hP _ (h.frob w hw φ e)
           onto := h.onto.imp fun _ a => ⟨a.1, hS.trans a.2.1, a.2.2⟩ }

theorem not_mem (hw : w ∈ T) : w ∉ Q := fun e => h.avoid w e 1 (by simpa)

theorem new (hJ : New K S J) (hT : ∀ q ∈ J, q.w ∈ T) : New K (S ∪ Q) J :=
  { hJ with not_mem := fun q hq e => e.elim (hJ.not_mem q hq) (h.not_mem (hT q hq)) }

end AuxSet
end ArtinSoluble.D
