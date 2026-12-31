import GaussianModel.Arakelov.Digits.AdmissibleForms
import GaussianModel.Arakelov.MatrixModules.MatrixEntries

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Motive
open RamanujanBound RamanujanBound.Variety Digit Finset Arakelov.Place
open GaussianVarieties.Jets (evalFst evalFst_mul box_deg_induction box_induction)
open GaussianFoundations (Site)

section
variable {k : Type} [CommRing k] {X Y : Variety k} {d d' : ℕ} (F : Frame X d) (F' : Frame Y d')

theorem tmul_eq (a : X.A) (b : Y.A) : (a ⊗ₜ[k] b : (X.prod Y).A) = (X.snd Y).ring b * (X.fst Y).ring a :=
  .symm ((Algebra.TensorProduct.tmul_mul_tmul ..).trans (by simp))

@[reducible] def frameProd : Frame (X.prod Y) (d + d') where
  V g := .of (F.V g.1 × F'.V g.2)
  vec _ p := (X.snd Y).ring (F'.vec _ p.2) * (X.fst Y).ring (F.vec _ p.1)
  cov _ p := F'.cov _ p.2 ∘ₗ evalFst (F.cov _ p.1)
  vec_mem _ _ := (X.prod Y).mul_mem ((X.snd Y).map_mem (F'.vec_mem ..)) ((X.fst Y).map_mem (F.vec_mem ..)) (Prod.ext (zero_add _) (add_zero _))
  sum h := box_deg_induction h (fun a m b n => by
    conv_rhs => rw [← F.sum m, ← F'.sum n, map_sum, map_sum, sum_mul_sum, sum_comm]
    simp only [LinearMap.comp_apply, evalFst_mul, map_smul, smul_eq_mul]
    refine (Fintype.sum_prod_type _).trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_)
    simp only [Algebra.smul_def, map_mul, Map.Linear.commutes, Algebra.algebraMap_self_apply]; ring) fun _ _ a b => by simp only [map_add, add_smul, sum_add_distrib, a, b]
  vec_digits _ h := ((F'.vec_digits _ (h.map (.snd ..))).map _).mul ((F.vec_digits _ (h.map (.fst ..))).map _)
  cov_digits p s h := by
    obtain ⟨V, x, y, few, hx, hy, e⟩ := h.tensor (k := k) (A := X.A) (B := Y.A)
    refine (Digits.univ_sum (f := fun i v => F.cov _ (p i).1 (x i v) * F'.cov _ (p i).2 (y i v))
      ((F.cov_digits (fun i : Σ i, V i => (p i.1).1) ((s.map (.fst ..)).comp _) (digits₁_iff.1 hx)).mul
        (F'.cov_digits (fun i : Σ i, V i => (p i.1).2) ((s.map (.snd ..)).comp _) (digits₁_iff.1 hy))) few).congr fun i => ?_
    rw [e, map_sum]; exact sum_congr rfl fun v _ => by rw [tmul_eq, LinearMap.comp_apply, evalFst_mul, map_smul]; rfl
  card_le s := have ⟨a, p⟩ := F.card_le (s.map (.fst ..)); have ⟨b, q⟩ := F'.card_le (s.map (.snd ..))
    ⟨a * b, fun i => (Fintype.card_prod ..).trans_le ((Nat.mul_le_mul (p i) (q i)).trans_eq (by ring))⟩

end

variable {τ : Maass.Scale} {Λ Λ' A B B' C : Type} [CommRing A] [CommRing B] [CommRing B'] [CommRing C] {V W V' W' : τ → Type}
  [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V' i)] [∀ i, Fintype (W' i)] (P : Place Λ V) (Q : Place Λ W) (P' : Place Λ' V') (Q' : Place Λ' W')

variable {φ : ∀ i, B →+ Matrix (V i) (W i) C} {ψ : ∀ i, A →+ Matrix (V' i) (W' i) B}

end Arakelov.Motive
