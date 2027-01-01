import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main

namespace ArtinSoluble.R.ModelComparison₂
open Function DiscreteCohomology Dual

section Card
variable {X Y T : Type}

noncomputable def ln (X : Type) : ℝ := Real.log (Nat.card X)

theorem exp_ln_eq_card (X : Type) [Finite X] [Nonempty X] : Real.exp (ln X) = Nat.card X :=
  Real.exp_log (Nat.cast_pos.2 Nat.card_pos)

theorem logCard_le_of_injective [Nonempty X] [Finite Y] (f : X → Y) (hf : Injective f) : ln X ≤ ln Y :=
  have := Finite.of_injective f hf
  Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (Nat.card_le_card_of_injective f hf))

variable [AddCommGroup X] [AddCommGroup Y]

end Card

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R X X₁ ι : Type} [Ring R] [AddCommGroup X] [Module R X]
  [AddCommGroup X₁] [Module R X₁] [Fintype ι] {S : Set (Place p)} {v : ι → Place p} {n : ℕ}

section Defs
variable (ρ : Representation R K.toSubgroup X)

def Loc (w : Place p) (N : K.toSubgroup → Submodule R X) : Submodule R (K.toSubgroup → X) where
  carrier := {c | (c ∈ Z1 ρ w.D ∧ ∀ g : K.toSubgroup, (g : 𝔾 p) ∉ w.D → c g = 0) ∧ ∀ g, c g ∈ N g}
  zero_mem' := by simp
  add_mem' a b := ⟨⟨add_mem a.1.1 b.1.1, fun g h => by simp [a.1.2 g h, b.1.2 g h]⟩, fun g => add_mem (a.2 g) (b.2 g)⟩
  smul_mem' r _ a := ⟨⟨Submodule.smul_mem _ r a.1.1, fun g h => by simp [a.1.2 g h]⟩, fun g => (N g).smul_mem r (a.2 g)⟩

def Orth (ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n))) (S : Set (Place p)) (v : ι → Place p)
    (N : ι → K.toSubgroup → Submodule R X) (i₀ : ι) : Set (Z1S ρ' S) :=
  {h | (∀ i, ∀ c ∈ Loc ρ (v i) (N i), pair (v i) AddMonoidHom.eval c h.1 = 0) ∧
    ∀ g : K.toSubgroup, (g : 𝔾 p) ∈ (v i₀).D → h.1 g = 0}

end Defs

variable {ρ : Representation R K.toSubgroup X} {ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n))}
  {ρ₁ : Representation R K.toSubgroup X₁} {ρ₁' : Representation ℤ K.toSubgroup (X₁ →+ ZMod (p ^ n))}

theorem card_loc_top {R' X' A : Type} [Ring R'] [AddCommGroup X'] [Module R' X'] [AddCommGroup A]
    {ρ' : Representation R' K.toSubgroup X'} {B : X →+ X' →+ A} (hB : IsDual ρ ρ' B) (w : Place p) :
    Nat.card (Loc ρ w ⊤) = Nat.card X ^ (1 + pDeg K w) * Nat.card (Z0 ρ' w.D) :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ => and_iff_left fun _ => trivial)).trans (card_Z1_local_euler_characteristic hB w)

theorem finite_loc (hρ : IsFin p ρ) (w : Place p) (N) : Finite (Loc ρ w N) := by
  obtain ⟨n, hn⟩ := hρ.torsion
  obtain ⟨ρ', hB⟩ := exists_dual hρ hn
  have := hρ.finite
  have := hB.right.finite
  have : Finite (Loc ρ w ⊤) := Nat.finite_of_card_ne_zero (by
    rw [card_loc_top hB]; exact (Nat.mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne')
  exact Finite.of_injective _ (Submodule.inclusion_injective (p := Loc ρ w N) (p' := Loc ρ w ⊤) fun _ h => ⟨h.1, fun _ => trivial⟩)

theorem ln_loc_top_eq_add (hB : IsDual ρ ρ' AddMonoidHom.eval) (w : Place p) :
    ln (Loc ρ w ⊤) = ln X + pDeg K w * ln X + ln (Z0 ρ' w.D) := by
  have := hB.left.finite
  have := hB.right.finite
  have := finite_loc hB.left w ⊤
  apply Real.exp_injective
  simp only [Real.exp_add, Real.exp_nat_mul, exp_ln_eq_card, card_loc_top hB]
  push_cast; ring

theorem dual_apply (hB : IsDual ρ ρ' AddMonoidHom.eval) (g : K.toSubgroup) (y x) :
    ρ' g y x = pmul (eps p g : ℤ_[p]) (y (ρ g⁻¹ x)) := by simpa using hB.equiv g (ρ g⁻¹ x) y

theorem dual_unram (hB : IsDual ρ ρ' AddMonoidHom.eval) {w : Place p} (hw : w ∉ pPlaces p) (h : TrivialOn ρ w.I) :
    TrivialOn ρ' w.I := fun g hg y => by
  ext x
  rw [dual_apply hB, h g⁻¹ (w.I.inv_mem hg), Place.eps_eq_one_of_mem_I hw hg, Units.val_one, pmul_one hB.tors]

structure Onto (ρ : Representation R K.toSubgroup X) (ρ₁ : Representation R K.toSubgroup X₁) (π : X →ₗ[R] X₁) : Prop where
  fin : IsFin p ρ
  fin₁ : IsFin p ρ₁
  surj : Surjective π
  comm : ∀ g x, π (ρ g x) = ρ₁ g (π x)

variable {π : X →ₗ[R] X₁}

theorem Onto.dual (h : Onto ρ ρ₁ π) : ∃ (n : ℕ) (ρ' : Representation ℤ K.toSubgroup (X →+ ZMod (p ^ n)))
    (ρ₁' : Representation ℤ K.toSubgroup (X₁ →+ ZMod (p ^ n))) (j : (X₁ →+ ZMod (p ^ n)) →+ X →+ ZMod (p ^ n)),
    IsDual ρ ρ' AddMonoidHom.eval ∧ IsDual ρ₁ ρ₁' AddMonoidHom.eval ∧ Injective j ∧ (∀ y x, j y x = y (π x)) ∧
      ∀ g y, ρ' g (j y) = j (ρ₁' g y) := by
  obtain ⟨n, hn⟩ := h.fin.torsion
  obtain ⟨ρ', hB⟩ := exists_dual h.fin hn
  obtain ⟨ρ₁', hB₁⟩ := exists_dual h.fin₁ (n := n) (h.surj.forall.2 fun x => by rw [← map_nsmul, hn, map_zero])
  refine ⟨n, ρ', ρ₁', π.toAddMonoidHom.compHom', hB, hB₁, fun a b e => AddMonoidHom.ext
    (h.surj.forall.2 fun x => DFunLike.congr_fun e x), fun _ _ => rfl, fun g y => ?_⟩
  ext x
  simp [dual_apply hB, dual_apply hB₁, h.comm]

theorem Onto.loc (h : Onto ρ ρ₁ π) (w : Place p) :
    (1 + pDeg K w) * (ln X - ln X₁) ≤ ln (Loc ρ w ⊤) - ln (Loc ρ₁ w ⊤) := by
  obtain ⟨n, ρ', ρ₁', j, hB, hB₁, hj, -, hc⟩ := h.dual
  have := hB.right.finite
  have := logCard_le_of_injective (X := Z0 ρ₁' w.D) (Y := Z0 ρ' w.D) (fun y => ⟨j y, fun g hg => by rw [hc, y.2 g hg]⟩)
    fun a b e => Subtype.ext (hj (congrArg Subtype.val e))
  rw [ln_loc_top_eq_add hB, ln_loc_top_eq_add hB₁]
  linarith

variable {q : Marked p} {τ φ : K.toSubgroup}

theorem cocycle_eq_zero_of_tau_of_frobenius (hq : q.IsOver K) (hτ : ↑τ = q.τ) (hφ : ↑φ = q.φ) {c} (hc : c ∈ Z1 ρ q.w.D) (h1 : c τ = 0)
    (h2 : c φ = 0) (g : K.toSubgroup) (hg : (g : 𝔾 p) ∈ q.w.D) : c g = 0 := by
  let H : Subgroup K.toSubgroup :=
    { carrier := {g | (g : 𝔾 p) ∈ q.w.D ∧ c g = 0}
      one_mem' := ⟨q.w.D.one_mem, Z1.map_one hc⟩
      mul_mem' a b := ⟨q.w.D.mul_mem a.1 b.1, by simp [hc.2 _ _ a.1 b.1, a.2, b.2]⟩
      inv_mem' {g} a := ⟨q.w.D.inv_mem a.1, by
        simpa [Z1.map_one hc, a.2] using (hc.2 g⁻¹ g (q.w.D.inv_mem a.1) a.1).symm⟩ }
  have m := hq.D_le (H.map K.toSubgroup.subtype).isClosed_topologicalClosure
    (subset_closure ⟨τ, ⟨hτ ▸ q.w.I_le_D hq.isTau.1.1, h1⟩, hτ⟩) (subset_closure ⟨φ, ⟨hφ ▸ hq.isFrob.mem_D, h2⟩, hφ⟩)
    ⟨hg, g.2⟩
  obtain ⟨U, hU⟩ := hc.1
  obtain ⟨_, hx, x, hH, rfl⟩ := mem_closure_iff.1 m {x | (g : 𝔾 p)⁻¹ * x ∈ U}
    (U.isOpen.preimage (continuous_const.mul continuous_id)) (by simp [one_mem])
  rw [← hU g (g⁻¹ * x) hg (q.w.D.mul_mem (q.w.D.inv_mem hg) hH.1) hx, mul_inv_cancel_left, hH.2]

theorem mem_Z0_deep (hq : q.IsOver K) (hφ : ↑φ = q.φ) (hρ : Smooth ρ) (hu : TrivialOn ρ q.w.I) {x : X} (h : ρ φ x = x) :
    x ∈ Z0 ρ q.w.D := fun g hg =>
  sub_eq_zero.1 (cocycle_eq_zero_of_tau_of_frobenius (τ := ⟨q.τ, hq.isTau.1.2⟩) (c := fun g => ρ g x - x) hq rfl hφ (B1_le_Z1 hρ ⟨x, fun _ _ => rfl⟩)
    (sub_eq_zero.2 (hu _ hq.isTau.1.1 x)) (sub_eq_zero.2 h) g hg)

theorem exists_injective_singularFinite (hq : q.IsDeep K) (hτ : ↑τ = q.τ) (hu : TrivialOn ρ q.w.I) :
    ∃ f : Loc ρ q.w ⊤ → Z0 ρ q.w.D × X, Injective f ∧ ∀ c, (f c).1 = c.1 τ := by
  have hI : (τ : 𝔾 p) ∈ q.w.I := hτ ▸ hq.isTau.1.1
  have hD := q.w.I_le_D hI
  refine ⟨fun c => (⟨c.1 τ, fun g hg => ?_⟩, c.1 ⟨q.φ, hq.isFrob.1⟩), fun a b e => ?_, fun _ => rfl⟩
  · have := congrArg c.1 (show g * τ = τ * g from Subtype.ext (hq.deep.commute ⟨hg, g.2⟩ ⟨hD, τ.2⟩))
    rwa [c.2.1.1.2 _ _ hg hD, c.2.1.1.2 _ _ hD hg, hu τ hI, add_comm, add_left_inj] at this
  ext g
  by_cases hg : (g : 𝔾 p) ∈ q.w.D
  · exact sub_eq_zero.1 (cocycle_eq_zero_of_tau_of_frobenius (φ := ⟨q.φ, hq.isFrob.1⟩) hq.1 hτ rfl (a - b).2.1.1
      (sub_eq_zero.2 (congrArg (·.1.1) e)) (sub_eq_zero.2 (congrArg (·.2) e)) g hg)
  · rw [a.2.1.2 g hg, b.2.1.2 g hg]

end ArtinSoluble.R.ModelComparison₂
