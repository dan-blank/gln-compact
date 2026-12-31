import GaussianModel.FormsAsCovers.MainTheorem.Tempered.Defs
import GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.CartanBound
import GaussianModel.QuaternionForms.Complements.Fields.Examples.SmithForm
import GaussianModel.FormsAsCovers.MainTheorem.Tempered.MatrixCoefficients.CapelliOperators

noncomputable section

namespace FormsAsCovers.Summit.Tempered

open Infinity Finset Newton
open Capelli hiding Q word
open Thom (Bdd Bdd₀)
open Tail (shiftW)
open scoped MatrixGroups ContDiff

variable {n N N' : ℕ} {κ ι : Type} {σ : ℝ} {μ : Bool → Fin n → ℂ} {u v : κ → Weights n} {D : Module.End ℂ (Weights n)} {w : Mat n → ℝ}

theorem shiftW_eq (γ : SL(n, ℂ)) (f : Weights n) : shiftW γ f = Capelli.translate 1 γ.toGL f :=
  Weights.ext fun g m => (Weights.of_apply m).trans (by rw [translate_apply, Units.val_one, one_mul]; rfl)

@[simp] theorem rights_nil : rights (n := n) [] = 1 := rfl

@[simp] theorem rights_cons (q L) : rights (n := n) (q :: L) = rightF q.1 q.2.1 q.2.2 * rights L := rfl

theorem rights_append (L L') : rights (n := n) (L ++ L') = rights L * rights L' := by simp [rights]

theorem commute_rights (h : ∀ e a b, Commute D (rightF e a b)) (L) : Commute D (rights L) := .list_prod_right _ _ (List.forall_mem_map.2 fun _ _ => h ..)

variable (n) in
def rightAlg : Subalgebra ℂ (Module.End ℂ (Weights n)) := Algebra.adjoin ℂ {B | ∃ e a b, rightF e a b = B}

theorem rightF_mem (e) (a b : Fin n) : rightF e a b ∈ rightAlg n := Algebra.subset_adjoin ⟨e, a, b, rfl⟩

theorem commute_rightAlg {B} (h : ∀ e a b, Commute D (rightF e a b)) (m : B ∈ rightAlg n) : Commute D B :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute m (by rintro _ ⟨e, a, b, rfl⟩; apply h)

theorem hasCharacter_of_commute {f} (h : HasCharacter μ f) (c : ∀ e c, Commute (capAt (leftFunDerivation e) c) D) : HasCharacter μ (D f) := fun e z =>
  (LinearMap.congr_fun (c e z).eq f).trans ((congrArg D (h e z)).trans (map_smul ..))

theorem hasCharacter_left {f} (h : HasCharacter μ f) (c : ∀ e a b, Commute D (rightF e a b)) : HasCharacter μ (D f) :=
  hasCharacter_of_commute h fun e z => capAt_rightF (n := n) e z ▸ (commute_rightAlg c (capAt_mem _ (rightF_mem e) z)).symm

theorem hasCharacter_right {f} (h : HasCharacter μ f) (m : D ∈ rightAlg n) : HasCharacter μ (D f) :=
  hasCharacter_of_commute h fun e z => commute_rightAlg (commute_rightF (capAt_envelope e z)) m

namespace IsCoef

theorem of_character (c : ∀ i, HasCharacter μ (u i)) (b : ∀ L : List _, L.length ≤ N →
    Bdd (invertibles n) (fun a : κ × SL(n, ℂ) => harish σ (a.2 · ·)) fun a => ⇑(shiftW a.2 (rights L (u a.1)))) : IsCoef σ μ N u := ⟨fun i => hasCharacter_iff.1 (c i), b⟩

theorem zero : IsCoef σ μ N fun _ : κ => 0 := ⟨fun _ _ _ => by simp, fun _ _ => (Bdd.zero isOpen_det).congr (by simp [shiftW_eq])⟩

variable (h : IsCoef σ μ N u)
include h

theorem character (i) : HasCharacter μ (u i) := hasCharacter_iff.2 (h.char i)

theorem mono (l : N' ≤ N) : IsCoef σ μ N' u := ⟨h.1, fun L k => h.2 L (k.trans l)⟩

theorem comp (j : ι → κ) : IsCoef σ μ N fun i => u (j i) := ⟨fun _ => h.1 _, fun L k => (h.2 L k).reindex (Prod.map j id)⟩

theorem add (k : IsCoef σ μ N v) : IsCoef σ μ N fun i => u i + v i :=
  ⟨fun i e c => by rw [smul_add, h.1, k.1, smul_add], fun L l => ((h.2 L l).add (k.2 L l)).congr (by simp [shiftW_eq])⟩

theorem smul {c : κ → ℂ} {B} (l : ∀ i, ‖c i‖ ≤ B) : IsCoef σ μ N fun i => c i • u i := by
  refine ⟨fun i e z => by rw [smul_comm, h.1, smul_comm], fun L k => (Bdd.smul (c := fun a _ => c a.1) ?_ (h.2 L k)).congr (by simp [shiftW_eq])⟩
  exact (Bdd.const (f := Prod.fst) (isOpen_univ.prod isOpen_det) fun _ _ => contDiffAt_fst).slice isOpen_det (isCompact_closedBall 0 B) (by simp)
    (t := fun a : κ × SL(n, ℂ) => c a.1) (by simpa using l ·.1)

theorem const_smul (c : ℂ) : IsCoef σ μ N fun i => c • u i := h.smul fun _ => le_rfl

theorem words (L) (l : N' + L.length ≤ N) : IsCoef σ μ N' fun i => rights L (u i) :=
  of_character (fun i => hasCharacter_right (h.character i) (list_prod_mem (List.forall_mem_map.2 fun _ _ => rightF_mem _ _ _))) fun L' k => by
    simpa [rights_append] using h.2 (L' ++ L) (by simp; omega)

theorem right (e a b) (l : N' < N := by omega) : IsCoef σ μ N' fun i => rightF e a b (u i) := h.words [(e, a, b)] l

theorem translate {t : κ → GL (Fin n) ℂ} {S} (c : IsCompact S) (sub : S ⊆ invertibles n) (m : ∀ i, Matrix.of.symm (t i).1 ∈ S) :
    IsCoef σ μ N fun i => Capelli.translate (t i) 1 (u i) :=
  of_character (fun i => hasCharacter_left (h.character i) (translate_rightF _)) fun L l =>
    ((h.2 L l).move (Φ := fun z : Mat n × Mat n => times z.1 z.2) isOpen_det isOpen_det (fun _ _ => by unfold times; fun_prop)
      (fun z m => (Matrix.det_mul (.of z.1) (.of z.2)).trans_ne (mul_ne_zero m.1 m.2)) c sub (m ·.1)).congr fun a g _ => by
        rw [← Module.End.mul_apply, ← (commute_rights (translate_rightF _) L).eq]
        simp [shiftW_eq, translate_apply, of_times, mul_assoc]

end IsCoef

theorem IsCoef.sum (s : Finset ι) {u : ι → κ → Weights n} (h : ∀ a ∈ s, IsCoef σ μ N (u a)) : IsCoef σ μ N fun i => ∑ a ∈ s, u a i := by
  simpa only [Finset.sum_fn] using sum_induction u (IsCoef σ μ N) (fun _ _ => .add) .zero h

variable (σ μ) in
def finiteOrder : Subalgebra ℂ (Module.End ℂ (Weights n)) where
  carrier := {D | ∀ N, ∃ N', ∀ {κ : Type} {u : κ → Weights n}, IsCoef σ μ N' u → IsCoef σ μ N fun i => D (u i)}
  algebraMap_mem' c N := ⟨N, (·.const_smul c)⟩
  add_mem' a b N := let ⟨i, a⟩ := a N; let ⟨j, b⟩ := b N; ⟨i + j, fun h => (a (h.mono (by simp))).add (b (h.mono (by simp)))⟩
  mul_mem' a b N := let ⟨i, a⟩ := a N; let ⟨j, b⟩ := b i; ⟨j, fun h => a (b h)⟩

end FormsAsCovers.Summit.Tempered
