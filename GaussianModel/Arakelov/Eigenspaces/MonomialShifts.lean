import GaussianModel.Arakelov.Eigenspaces.RationalSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground GaussianFoundations GaussianFoundations.Laurent
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler)
open Fintype (card)
open scoped Nat
variable [Ground] [Plain] {J Λ ν γ α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] [Fintype γ] [DecidableEq γ] [Fintype α]
  {S S' : Set Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J Λ U} (𝒟 : 𝔖.Descent ν S) (s : γ ↪ Site)

theorem IsSub.bind {κ : J → Type} [∀ j, Fintype (κ j)] [∀ j, DecidableEq (κ j)] {ℱ : ℕ → Filter (∀ j, F →+* Matrix (κ j) (κ j) Ops)} {Y} (h : ∀ n, IsSub (ℱ n) Y) : IsSub (atTop.bind ℱ) Y :=
  fun ε p => eventually_bind.2 (.of_forall (h · ε p))

theorem exists_stride : ∃ n : τ → ℕ, ∀ q > 0, ∀ᶠ i in τ.𝒰, q ∣ n i ∧ n i * q ∣ τ.N i :=
  ⟨fun i => (Nat.findGreatest (fun m => m ! * m ! ∣ τ.N i) (τ.N i))!, fun q p => ((dvd ⟨q ! * q !, by positivity⟩).and (τ.tendsto_N.eventually_ge_atTop q)).mono fun i h =>
    have d := Nat.dvd_factorial p (Nat.le_findGreatest (P := fun m => m ! * m ! ∣ τ.N i) h.2 h.1)
    ⟨d, (mul_dvd_mul_left _ d).trans (Nat.findGreatest_spec (P := fun m => m ! * m ! ∣ τ.N i) h.2 h.1)⟩⟩

def stride : τ → ℕ := exists_stride.choose

open Fin.NatCast in
def rotation : Multiplicative (τ → γ → ℕ) →* ∀ i, Matrix (γ → Fin (τ.N i)) (γ → Fin (τ.N i)) Qbar where
  toFun m i := of fun p q => if (fun a => p a + (m.toAdd i a : ℕ)) = q then 1 else 0
  map_one' := by ext; simp [one_apply]
  map_mul' m n := by ext i p q; rw [Pi.mul_apply, mul_apply, Fintype.sum_eq_single fun a => p a + (m.toAdd i a : ℕ)] <;> simp [add_assoc]; grind

def shift (m : τ → γ → ℕ) : Arakelov.Legs τ Qbar := .ofMatrix s (rotation (.ofAdd m))

theorem size_of_boole {V : τ → Type} {f : ∀ i, Matrix (V i) (V i) Qbar} (h : ∀ i p q, f i p q = 0 ∨ f i p q = 1) : Entries (matrices.Size 0) f := .const (.const 1) h
theorem size_rotation (m : Multiplicative (τ → γ → ℕ)) : Entries (matrices.Size 0) (rotation m) := size_of_boole fun _ _ _ => (ite_eq_or_eq ..).symm

theorem lies_shift (m) : Lies (.range s) (admissibleSiteAction.op (shift s m)) := lies_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s ((size_rotation _).imp (·.adm)))
theorem mor_shift (m) : (toMap (admissibleSiteAction.op (shift s m))).Mor 0 fun _ => 0 := mor_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s (size_rotation _))

theorem exists_tower {Q : ℕ} (pos : 0 < Q) (H : ℕ) : ∃ p : (γ → Fin (H + 1)) → Ops, CompleteOrthogonalIdempotents p ∧ (∀ k, Lies (.range s) (p k) ∧ (toMap (p k)).Mor 0 fun _ => 0) ∧
    ∀ a, letI t := admissibleSiteAction.op (shift s fun i => Pi.single a (stride i / Q)); (∀ k, p (k + Pi.single a 1) * t = t * p k) ∧ ‖∑ k with k a = 0, p k‖ ≤ 1 / (H + 1) := by
  open Fin.NatCast in
  let level (i) (p : γ → Fin (τ.N i)) : γ → Fin (H + 1) := fun a => -(p a / (stride i / Q) : ℕ)
  let P (k i) := diagonal fun p => if level i p = k then (1 : Qbar) else 0
  have size (k) : Entries (matrices.Size 0) (P k) := size_of_boole fun _ _ _ => by simp only [P, diagonal_apply]; split_ifs <;> simp
  have mem {f} (h : Entries (matrices.Size 0) f) := Arakelov.Legs.ofMatrix_mem (S := .univ) s (h.imp (·.adm))
  let p (k) := admissibleSiteAction.op (.ofMatrix s (P k))
  have mul {f g} (a b) := (admissibleSiteAction.op_mul (@mem f a) (@mem g b)).symm.trans (congrArg _ (map_mul (Arakelov.Legs.ofMatrix s) ..).symm)
  have all : CompleteOrthogonalIdempotents p := ⟨OrthogonalIdempotents.iff_mul_eq.2 fun k l => (mul (size k) (size l)).trans (by
      rw [show P k * P l = if k = l then P k else 0 by split_ifs <;> ext <;> simp [P, diagonal_apply] <;> grind]; split_ifs <;> simp [p]),
    by rw [← admissibleSiteAction.op_sum fun k _ => mem (size k), ← map_sum, show ∑ k, P k = 1 by ext; simp [P, Matrix.sum_apply, diagonal_apply, one_apply]]; simp⟩
  refine ⟨p, all, fun k => ⟨lies_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s ((size k).imp (·.adm))), mor_admissibleSiteAction (Arakelov.Legs.ofMatrix_mem s (size k))⟩, fun a => ?_⟩
  set t := admissibleSiteAction.op (shift s fun i => Pi.single a (stride i / Q))
  have step (k) : p (k + Pi.single a 1) * t = t * p k := by
    refine (mul (size _) (size_rotation _)).trans (.trans (congrArg _ ((Arakelov.Legs.ofMatrix_eq s).2 ?_)) (mul (size_rotation _) (size k)).symm)
    filter_upwards [exists_stride.choose_spec Q pos, exists_stride.choose_spec _ H.succ_pos] with i x y
    have d : stride i / Q * (H + 1) ∣ τ.N i := (mul_dvd_mul_right (Nat.div_dvd_of_dvd x.1) _).trans y.2
    ext u v; simp only [Pi.mul_apply, P, diagonal_mul, mul_diagonal]; change _ * ite .. = ite .. * _
    rw [mul_ite, ite_mul _ 1 0 (ite ..)]; refine ite_congr rfl (fun e => ?_) (by simp)
    suffices level i u = level i v + Pi.single a 1 by simp [this]
    subst e; funext b
    obtain rfl | ne := eq_or_ne b a; swap; simp [level, ne]
    suffices k : ((u b + Fin.ofNat _ (stride i / Q)).1 / (stride i / Q)) % (H + 1) = (u b / (stride i / Q) + 1) % (H + 1) by
      replace k : Fin.ofNat (H + 1) _ = Fin.ofNat _ _ := Fin.ext k
      simp only [Fin.ofNat_eq_cast] at k; simp [level, k]
    rw [Fin.val_add, Fin.val_ofNat, Nat.add_mod_mod, ← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d, Nat.mod_mul_right_div_self,
      Nat.add_div_right _ (Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd d) (τ.N_pos i))]
  have unit : t * admissibleSiteAction.op (shift s fun i => (τ.N i - 1) • Pi.single a (stride i / Q)) = 1 := (mul (size_rotation _) (size_rotation _)).trans <| by
    rw [← map_mul, show rotation _ = 1 from .trans (funext fun i => Matrix.ext fun _ _ => if_congr (iff_of_eq (congrArg (· = _) (funext fun b => congrArg _ (Fin.ext ?_)))) rfl rfl) rotation.map_one]
    · simp
    · change (_ + (τ.N i - 1) * _) % τ.N i = 0; rw [toAdd_ofAdd, ← one_add_mul, Nat.add_sub_cancel' (m := 1) (τ.N_pos i)]; simp
  let q (c) := ∑ k with k a = c, p k
  have le (c) : ‖q (c + 1)‖ ≤ ‖q c‖ := by
    rw [← mul_one (q _), ← unit, ← mul_assoc, show q (c + 1) * t = t * q c by
      simp only [q, Finset.sum_mul, Finset.mul_sum]; exact .symm (Finset.sum_equiv (.addRight (Pi.single a 1)) (by simp) (by simp [step]))]
    exact (Neumann.mul_le_left ..).trans (Neumann.mul_le_right ..)
  have sum (A : Finset _) : ‖∑ k ∈ A, p k‖ = ∑ k ∈ A, ‖p k‖ := by
    induction A using Finset.cons_induction with
    | empty => simp
    | cons k A m ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih, Neumann.add (all.idem k) all.isIdempotentElem_sum (all.mul_sum_of_notMem m) (by simp [Finset.sum_mul, all.mul_eq, m])]
  refine ⟨step, (le_div_iff₀' (by positivity)).2 ?_⟩
  have := Finset.card_nsmul_le_sum .univ (‖q ·‖) ‖q 0‖ fun c _ => le_trans (by simpa using le (.last H)) (Fin.antitone_iff_succ_le (f := (‖q ·‖)).2 (by simpa using le ·.castSucc) c.le_last)
  rw [Finset.sum_congr rfl fun _ _ => sum _, Finset.sum_fiberwise, ← sum, all.complete] at this; simpa using this

namespace Scene.Light
variable {x : (𝔖.M ν)ˣ}

theorem mono (h : 𝔖.Light S ε x) (l : S ⊆ S') : 𝔖.Light S' ε x := h.rec (fun p h => .of p (h · · · |>.imp_left (·.mono l))) (fun _ => inv) (fun _ _ => mul) fun _ l h => h.le l

end Scene.Light

end Arakelov.Eigen
