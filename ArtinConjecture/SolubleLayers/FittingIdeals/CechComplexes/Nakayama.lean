import ArtinConjecture.SolubleLayers.FittingIdeals.ConditionAtP.FixedVectors
noncomputable section
namespace ArtinSoluble.R.Glue
open Function
variable {S Υ A B C : Type} [CommRing S] [Group Υ] [Fintype Υ] [AddCommGroup A] [Module S A]
  [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] {v : S} {p : ℕ} [Fact p.Prime]

structure Nice (v : S) (A : Type) [AddCommGroup A] [Module S A] : Prop where
  sum : ∀ a : ℕ → A, ∃ x : ℕ → A, ∀ n, x n = a n + v • x (n + 1)
  sep : ∀ x : ℕ → A, (∀ n, x n = v • x (n + 1)) → x 0 = 0
  tf : ∀ x : A, v • x = 0 → x = 0
  nat : ∀ n : ℕ, n ≠ 0 → ∀ x : A, n • x = 0 → x = 0

theorem Nice.pi {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module S (M i)] (h : ∀ i, Nice v (M i)) :
    Nice v (∀ i, M i) where
  sum a := by
    choose x hx using fun i => (h i).sum (a · i)
    exact ⟨fun n i => x i n, fun n => funext fun i => hx i n⟩
  sep x hx := funext fun i => (h i).sep (x · i) fun n => congrFun (hx n) i
  tf x hx := funext fun i => (h i).tf _ (congrFun hx i)
  nat n hn x hx := funext fun i => (h i).nat n hn _ (congrFun hx i)

theorem norm_apply (ρ : Representation S Υ A) (x) : ρ.norm x = ∑ g, ρ g x := by simp [Representation.norm]

theorem map_norm {ρ : Representation S Υ A} {σ : Representation S Υ B} {F : Type} [FunLike F A B]
    [AddMonoidHomClass F A B] (α : F) (h : ∀ g x, α (ρ g x) = σ g (α x)) (x) : α (ρ.norm x) = σ.norm (α x) := by
  simp [norm_apply, h]

theorem onto_of_norms (hΥ : IsPGroup p Υ) (ρ : Representation S Υ A) (σ : Representation S Υ B)
    (hA : ∀ x : A, p • x = 0) (hB : ∀ x : B, p • x = 0) (α : A →ₗ[S] B) (hα : ∀ g x, α (ρ g x) = σ g (α x))
    (h : ∀ b, (∀ g, σ g b = b) → ∃ a, α (ρ.norm a) = b) (b : B) : ∃ a, α a = b ∧ (σ.norm b = 0 → ρ.norm a = 0) := by
  have : Module (ZMod p) A := AddCommGroup.zmodModule hA
  have : Module (ZMod p) B := AddCommGroup.zmodModule hB
  obtain ⟨s, hs⟩ : ∃ s : B →+ A, ∀ b, (∃ a, α (ρ.norm a) = b) → α (ρ.norm (s b)) = b := by
    let φ := (α ∘ₗ ρ.norm).toAddMonoidHom.toZModLinearMap p
    obtain ⟨s, hs⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    obtain ⟨s, rfl⟩ := s.exists_extend
    exact ⟨s, fun b hb => congrArg Subtype.val (LinearMap.congr_fun hs ⟨b, hb⟩)⟩
  obtain ⟨t, ht, ht'⟩ : ∃ t : B →+ A, (∀ g x, t (σ g x) = ρ g (t x)) ∧ ∀ b, (∀ g, σ g b = b) → α (t b) = b := by
    refine ⟨.mk' (fun b => ∑ g, ρ g (s (σ g⁻¹ b))) (by simp [Finset.sum_add_distrib]), fun g x => ?_, fun b hb => ?_⟩
    · simp only [AddMonoidHom.mk'_apply, map_sum]
      exact (Fintype.sum_equiv (.mulLeft g) _ _ (by simp)).symm
    · simpa only [AddMonoidHom.mk'_apply, hb, norm_apply] using hs b (h b hb)
  obtain ⟨T, hT⟩ : ∃ T : Module.End (ZMod p) B, ∀ b, T b = b - α (t b) :=
    ⟨(AddMonoidHom.id B - α.toAddMonoidHom.comp t).toZModLinearMap p, fun _ => rfl⟩
  have hTn (n : ℕ) g b : (T ^ n) (σ g b) = σ g ((T ^ n) b) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [pow_succ', ih, hT, ht, hα]
  have nil : ∀ᶠ n : ℕ in Filter.atTop, (T ^ n) b = 0 := by
    refine Local.unipotent_induction (Local.toZModRepresentation p σ) ⊥ hΥ
      { carrier := {b | ∀ᶠ n : ℕ in Filter.atTop, (T ^ n) b = 0}
        zero_mem' := .of_forall fun _ => map_zero _
        add_mem' := fun x y => (Filter.Eventually.and x y).mono fun n e => by simp [e]
        smul_mem' := fun c _ x => Filter.Eventually.mono x fun n e => by simp [e] }
      (fun g w hw => Filter.Eventually.mono hw fun n e => (hTn n g w).trans (by simp [e])) (fun w _ hw => ?_) (w := b) (by simp)
    obtain ⟨n, hn : ∀ g, (T ^ n) (σ g w - w) = 0⟩ := (Filter.eventually_all.2 hw).exists
    refine Filter.eventually_atTop.2 ⟨n + 1, fun k hk => Module.End.pow_map_zero_of_le hk ?_⟩
    rw [pow_succ', Module.End.mul_apply, hT, ht' _ (by simpa [hTn, sub_eq_zero] using hn), sub_self]
  obtain ⟨n, hn⟩ := nil.exists
  clear nil
  induction n generalizing b with
  | zero => exact ⟨0, by simpa using hn.symm, by simp⟩
  | succ n ih =>
    obtain ⟨a, e, e'⟩ := ih (T b) hn
    refine ⟨a + t b, by simp [e, hT], fun k => ?_⟩
    have : ρ.norm (t b) = 0 := by rw [← map_norm t ht, k, map_zero]
    rw [map_add, this, add_zero, e']
    rw [hT, map_sub, k, ← map_norm α hα, this]; simp

variable (Υ v) in
structure Obj where
  (M M' : Type)
  [add : AddCommGroup M]
  [add' : AddCommGroup M']
  [mod : Module S M]
  [mod' : Module S M']
  ρ : Representation S Υ M
  ν : M →ₗ[S] M'
  nice : Nice v M
  ind : ∃ θ : M →ₗ[S] M, ∀ x, ∑ g, ρ g (θ (ρ g⁻¹ x)) = x
  surj : Surjective ν
  ker : ∀ x, ν x = 0 ↔ ∃ y, v • y = ρ.norm x

attribute [instance] Obj.add Obj.add' Obj.mod Obj.mod'

variable {X Y Z : Obj Υ v}

end ArtinSoluble.R.Glue
