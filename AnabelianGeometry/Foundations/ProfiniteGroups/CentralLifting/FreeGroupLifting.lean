import AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Datum
import AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Main

noncomputable section

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem ext_open {Q : Type} [Group Q] {d : ℕ} {x : Fin d → E}
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup E) : Set E))
    (φ₁ φ₂ : E →* Q) (h₁ : IsOpen (φ₁.ker : Set E)) (h₂ : IsOpen (φ₂.ker : Set E))
    (h : ∀ i, φ₁ (x i) = φ₂ (x i)) : φ₁ = φ₂ := by
  have hle : φ₁.ker ⊓ φ₂.ker ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    intro g hg
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hg
    show φ₁ g = φ₂ g
    rw [hg.1, hg.2]
  have hopen : IsOpen ((MonoidHom.eqLocus φ₁ φ₂ : Subgroup E) : Set E) :=
    Subgroup.isOpen_mono hle (by rw [Subgroup.coe_inf]; exact h₁.inter h₂)
  have hcl := Subgroup.isClosed_of_isOpen _ hopen
  have hcs : Subgroup.closure (Set.range x) ≤ MonoidHom.eqLocus φ₁ φ₂ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact h i
  ext g
  exact closure_minimal hcs hcl (hd g)

end

end G
end PadicSections


namespace PadicSections
namespace G

section
variable (l : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def ContinuousCharactersZMod : Subgroup (↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) where
  carrier := {f | IsOpen ((f.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))}
  one_mem' := by
    show IsOpen (((1 : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)).ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))
    rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ
  mul_mem' {f g} hf hg := by
    have hf' : IsOpen ((f.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G)) := hf
    have hg' : IsOpen ((g.ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G)) := hg
    refine Subgroup.isOpen_mono (H₁ := f.ker ⊓ g.ker) ?_ (by rw [Subgroup.coe_inf]; exact hf'.inter hg')
    intro t ht
    rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at ht
    rw [MonoidHom.mem_ker, MonoidHom.mul_apply, ht.1, ht.2, one_mul]
  inv_mem' {f} hf := by
    show IsOpen (((f⁻¹).ker : Subgroup ↥(⊤ : Subgroup G)) : Set ↥(⊤ : Subgroup G))
    have : (f⁻¹).ker = f.ker := by
      ext t; rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    rw [this]; exact hf

variable {l G}

def CharactersTrivialAt {m : ℕ} (x : Fin m → G) : Subgroup (ContinuousCharactersZMod l G) where
  carrier := {χ | ∀ i, (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, Subgroup.mem_top _⟩ = 1}
  one_mem' := fun i => rfl
  mul_mem' {a b} ha hb i := by
    show (a : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩ *
      (b : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩ = 1
    rw [ha i, hb i, one_mul]
  inv_mem' {a} ha i := by
    show ((a : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨x i, _⟩)⁻¹ = 1
    rw [ha i, inv_one]

theorem charactersTrivialAt_zero (x : Fin 0 → G) : CharactersTrivialAt (l := l) x = ⊤ := by
  ext χ
  simp only [Subgroup.mem_top, iff_true]
  intro i; exact i.elim0

theorem card_characters_trivial_at_step (hl : l.Prime) {m : ℕ} (x : Fin m → G) (g : G)
    (χ : ContinuousCharactersZMod l G) (hχ : χ ∈ CharactersTrivialAt x)
    (hg : (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ⟨g, Subgroup.mem_top _⟩ ≠ 1) :
    Nat.card (CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G)) * l = Nat.card (CharactersTrivialAt (l := l) x) := by
  let ρ : CharactersTrivialAt (l := l) x →* Multiplicative (ZMod l) :=
    { toFun := fun ψ => ((ψ : ContinuousCharactersZMod l G) : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l))
        ⟨g, Subgroup.mem_top _⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hle : CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G) ≤ CharactersTrivialAt x := by
    intro ψ hψ i
    exact hψ i.succ
  have hker : ρ.ker = (CharactersTrivialAt (l := l) (Fin.cons g x : Fin (m + 1) → G)).subgroupOf (CharactersTrivialAt x) := by
    ext ψ
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro h i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h
      · exact ψ.2 j
    · intro h
      exact h 0
  have hrange : Nat.card ρ.range = l := by
    have hdvd : Nat.card ρ.range ∣ l := by
      haveI : NeZero l := ⟨hl.ne_zero⟩
      have := Subgroup.card_subgroup_dvd_card ρ.range
      rwa [Nat.card_eq_fintype_card (α := Multiplicative (ZMod l)), Fintype.card_multiplicative,
        ZMod.card] at this
    rcases hl.eq_one_or_self_of_dvd _ hdvd with h | h
    · exfalso
      have hb := Subgroup.eq_bot_of_card_eq _ h
      apply hg
      have : ρ ⟨χ, hχ⟩ ∈ ρ.range := ⟨_, rfl⟩
      rw [hb, Subgroup.mem_bot] at this
      exact this
    · exact h
  have h1 := Subgroup.card_mul_index ρ.ker
  rw [Subgroup.index_ker, hrange, hker,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  exact h1

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {l : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem exists_family_separating_cgChar (hl : l.Prime) (d : ℕ) (hd : CgD l (⊤ : Subgroup G) d) :
    ∃ x : Fin d → G, ∀ χ₁ χ₂ : CgChar l (⊤ : Subgroup G),
      (∀ i, χ₁.1 ⟨x i, Subgroup.mem_top _⟩ = χ₂.1 ⟨x i, Subgroup.mem_top _⟩) → χ₁ = χ₂ := by
  have hCh : Nat.card (ContinuousCharactersZMod l G) = l ^ d := by
    rw [← hd]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  have hl1 : 1 < l := hl.one_lt
  have key : ∀ m, m ≤ d → ∃ x : Fin m → G, Nat.card (CharactersTrivialAt (l := l) x) = l ^ (d - m) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ?_⟩
      rw [charactersTrivialAt_zero, Subgroup.card_top, hCh, Nat.sub_zero]
    | succ m ih =>
      intro hm
      obtain ⟨x, hx⟩ := ih (Nat.le_of_succ_le hm)
      have hdm : d - m = (d - (m + 1)) + 1 := by omega
      have hne : ∃ χ ∈ CharactersTrivialAt (l := l) x, χ ≠ 1 := by
        by_contra hall
        push_neg at hall
        have hb : CharactersTrivialAt (l := l) x = ⊥ := (Subgroup.eq_bot_iff_forall _).mpr hall
        rw [hb, Subgroup.card_bot, hdm, pow_succ] at hx
        have : l ≤ 1 := by
          calc l ≤ l ^ (d - (m + 1)) * l := Nat.le_mul_of_pos_left l (pow_pos hl.pos _)
            _ = 1 := hx.symm
        omega
      obtain ⟨χ, hχ, hχ1⟩ := hne
      have hχ1' : (χ : ↥(⊤ : Subgroup G) →* Multiplicative (ZMod l)) ≠ 1 := by
        intro h; apply hχ1; exact Subtype.ext h
      obtain ⟨t, ht⟩ := DFunLike.ne_iff.mp hχ1'
      have hst := card_characters_trivial_at_step hl x t.1 χ hχ (by simpa using ht)
      refine ⟨Fin.cons t.1 x, ?_⟩
      rw [hx, hdm, pow_succ] at hst
      exact Nat.eq_of_mul_eq_mul_right hl.pos hst
  obtain ⟨x, hx⟩ := key d le_rfl
  rw [Nat.sub_self, pow_zero] at hx
  have hb := Subgroup.eq_bot_of_card_eq _ hx
  refine ⟨x, fun χ₁ χ₂ h => ?_⟩
  let a : ContinuousCharactersZMod l G := ⟨χ₁.1, χ₁.2⟩
  let b : ContinuousCharactersZMod l G := ⟨χ₂.1, χ₂.2⟩
  have hab : a * b⁻¹ ∈ CharactersTrivialAt (l := l) x := by
    intro i
    show χ₁.1 ⟨x i, _⟩ * (χ₂.1 ⟨x i, _⟩)⁻¹ = 1
    rw [h i, mul_inv_cancel]
  rw [hb, Subgroup.mem_bot, mul_inv_eq_one] at hab
  exact Subtype.ext (congrArg Subtype.val hab)

end

end G
end PadicSections

end
