import AnabelianGeometry.Foundations.FreeProPGroup.BurnsideBasisGeneration

namespace PadicSections
namespace G

def CharacterFixingAutomorphisms.K (l : ℕ) (Q : Type) [Group Q] : Subgroup Q :=
  ⨅ χ : Q →* Multiplicative (ZMod l), χ.ker

def CharacterFixingAutomorphisms.S (l : ℕ) (Q : Type) [Group Q] : Type :=
  {y : Q → Q // ∀ x, x⁻¹ * y x ∈ CharacterFixingAutomorphisms.K l Q}

def CharacterFixingAutomorphisms.A (l : ℕ) (Q : Type) [Group Q] : Subgroup (MulAut Q) where
  carrier := {φ | ∀ χ : Q →* Multiplicative (ZMod l), ∀ x, χ (φ x) = χ x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb χ x => by
    show χ (a (b x)) = χ x
    rw [ha χ, hb χ]
  inv_mem' := fun {a} ha χ x => by
    have := ha χ (a⁻¹ x)
    have e : a (a⁻¹ x) = x := by simp
    rw [e] at this
    exact this.symm

theorem CharacterFixingAutomorphisms.mem_K {l : ℕ} {Q : Type} [Group Q] {k : Q} :
    k ∈ CharacterFixingAutomorphisms.K l Q ↔ ∀ χ : Q →* Multiplicative (ZMod l), χ k = 1 := by
  simp [CharacterFixingAutomorphisms.K, Subgroup.mem_iInf, MonoidHom.mem_ker]

instance CharacterFixingAutomorphisms.act (l : ℕ) (Q : Type) [Group Q] :
    MulAction (CharacterFixingAutomorphisms.A l Q) (CharacterFixingAutomorphisms.S l Q) where
  smul φ y := ⟨fun x => (φ : MulAut Q) (y.1 x), fun x => by
    rw [CharacterFixingAutomorphisms.mem_K]
    intro χ
    have h1 := (CharacterFixingAutomorphisms.mem_K.mp (y.2 x)) χ
    rw [map_mul, map_inv] at h1 ⊢
    rw [φ.2 χ]
    exact h1⟩
  one_smul y := rfl
  mul_smul a b y := rfl

end G
end PadicSections

namespace PadicSections
namespace G

theorem CharacterFixingAutomorphisms.gen {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) (y : CharacterFixingAutomorphisms.S l Q) :
    Subgroup.closure (Set.range y.1) = ⊤ := by
  by_contra h
  obtain ⟨χ, hχ, g, hg⟩ := PadicSections.U.FreeGenBurnside.finite_char l Q hQ _ h
  have h1 := (CharacterFixingAutomorphisms.mem_K.mp (y.2 g)) χ
  rw [map_mul, map_inv, hχ _ (Subgroup.subset_closure ⟨g, rfl⟩), mul_one, inv_eq_one] at h1
  exact hg h1

noncomputable def CharacterFixingAutomorphisms.eqv (l : ℕ) (Q : Type) [Group Q] :
    CharacterFixingAutomorphisms.S l Q ≃ (Q → CharacterFixingAutomorphisms.K l Q) where
  toFun y x := ⟨x⁻¹ * y.1 x, y.2 x⟩
  invFun k := ⟨fun x => x * (k x : Q), fun x => by simp⟩
  left_inv y := by
    apply Subtype.ext; funext x; simp
  right_inv k := by
    funext x; apply Subtype.ext; simp

theorem CharacterFixingAutomorphisms.card_S {l : ℕ} [Fact l.Prime] {Q : Type} [Group Q] [Finite Q]
    (hQ : IsPGroup l Q) : ∃ n, Nat.card (CharacterFixingAutomorphisms.S l Q) = l ^ n := by
  obtain ⟨m, hm⟩ := (IsPGroup.iff_card.mp (hQ.to_subgroup (CharacterFixingAutomorphisms.K l Q)))
  refine ⟨m * Nat.card Q, ?_⟩
  rw [Nat.card_congr (CharacterFixingAutomorphisms.eqv l Q), Nat.card_fun, hm, pow_mul]

end G
end PadicSections
