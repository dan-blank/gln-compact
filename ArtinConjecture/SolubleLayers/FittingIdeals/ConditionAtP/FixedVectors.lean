import Mathlib
namespace ArtinSoluble.R.Local
variable {p : ℕ} [hp : Fact p.Prime] {Γ W : Type} [Group Γ] [AddCommGroup W]

def toZModRepresentation {R : Type} [Ring R] [Module R W] (p : ℕ) [Module (ZMod p) W] (ρ : Representation R Γ W) :
    Representation (ZMod p) Γ W where
  toFun g := (ρ g).toAddMonoidHom.toZModLinearMap p
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

section
variable [Module (ZMod p) W] (ρ : Representation (ZMod p) Γ W) (N : Subgroup Γ) [hN : N.Normal] [N.FiniteIndex]
  (hNp : ∀ g : Γ, ∃ n, g ^ p ^ n ∈ N)

omit [N.FiniteIndex] in
theorem fixed_smul {w : W} (hw : ∀ n ∈ N, ρ n w = w) (g : Γ) : ∀ n ∈ N, ρ n (ρ g w) = ρ g w := by
  intro n hn
  have := congrArg (ρ g) (hw _ (hN.conj_mem' n hn g))
  simpa using this

include hNp
theorem exists_fixed (T : Submodule (ZMod p) W) (hT : ∀ g, ∀ w ∈ T, ρ g w ∈ T) {w : W} (hwT : w ∈ T) (h0 : w ≠ 0)
    (hw : ∀ n ∈ N, ρ n w = w) : ∃ a ∈ T, a ≠ 0 ∧ ∀ g, ρ g a = a := by
  let A := Submodule.span (ZMod p) (Set.range fun g => ρ g w)
  have hfin : (Set.range fun g => ρ g w).Finite := by
    refine (Set.finite_range fun g : Γ ⧸ N => ρ g.out w).subset ?_
    rintro _ ⟨g, rfl⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N g
    exact ⟨g, by simp [hn, hw n n.2]⟩
  have : Module.Finite (ZMod p) A := Module.Finite.span_of_finite _ hfin
  have : Finite A := Module.finite_of_finite (ZMod p)
  have hA : ∀ g, A ≤ A.comap (ρ g) := fun g => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩; exact Submodule.subset_span ⟨g * h, by simp⟩)
  have hAT : A ≤ T := Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact hT h w hwT)
  have hAN : ∀ n ∈ N, A ≤ LinearMap.eqLocus (ρ n) LinearMap.id := fun n hn => Submodule.span_le.2 (by
    rintro _ ⟨h, rfl⟩; exact fixed_smul ρ N hw h n hn)
  letI : MulAction Γ A :=
    { smul g a := ⟨ρ g a, hA g a.2⟩
      one_smul a := Subtype.ext (show ρ 1 a = a by simp)
      mul_smul g h a := Subtype.ext (show ρ (g * h) a = ρ g (ρ h a) by simp) }
  let P := (MulAction.toPermHom Γ A).range
  have hP : IsPGroup p P := by
    rintro ⟨_, g, rfl⟩
    obtain ⟨n, hn⟩ := hNp g
    refine ⟨n, Subtype.ext ?_⟩
    change MulAction.toPermHom Γ A g ^ p ^ n = 1
    rw [← map_pow]; ext a; exact hAN _ hn a.2
  have hd : p ∣ Nat.card A := by
    let a : A := ⟨w, Submodule.subset_span ⟨1, by simp⟩⟩
    have : addOrderOf a = p := addOrderOf_eq_prime (ZModModule.char_nsmul_eq_zero p a)
      fun h => h0 (congrArg Subtype.val h)
    exact (dvd_of_eq this.symm).trans (addOrderOf_dvd_natCard a)
  obtain ⟨b, hb, hb0⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point A hd (a := 0) (by
    rintro ⟨_, g, rfl⟩; exact Subtype.ext (map_zero (ρ g)))
  exact ⟨b, hAT b.2, fun h => hb0 (Subtype.ext h.symm), fun g => congrArg Subtype.val (hb ⟨_, g, rfl⟩)⟩

theorem unipotent_induction (S : Submodule (ZMod p) W) (hS : ∀ g, ∀ w ∈ S, ρ g w ∈ S)
    (step : ∀ w, (∀ n ∈ N, ρ n w = w) → (∀ g, ρ g w - w ∈ S) → w ∈ S) {w : W} (hw : ∀ n ∈ N, ρ n w = w) :
    w ∈ S := by
  by_contra h
  let F : Submodule (ZMod p) W := ⨅ n ∈ N, LinearMap.eqLocus (ρ n) LinearMap.id
  have hF : ∀ w, w ∈ F ↔ ∀ n ∈ N, ρ n w = w := by simp [F]
  obtain ⟨_, ⟨a, ha, rfl⟩, h0, hf⟩ := exists_fixed (ρ.quotient S hS) N hNp (F.map S.mkQ)
    (by rintro g _ ⟨a, ha, rfl⟩; exact ⟨ρ g a, (hF _).2 (fixed_smul ρ N ((hF _).1 ha) g), rfl⟩)
    (w := S.mkQ w) ⟨w, (hF _).2 hw, rfl⟩ (by simpa using h) (fun n hn => congrArg S.mkQ (hw n hn))
  exact h0 ((Submodule.Quotient.mk_eq_zero S).2 (step a ((hF _).1 ha) fun g => (Submodule.Quotient.eq S).1 (hf g)))

end
end ArtinSoluble.R.Local
