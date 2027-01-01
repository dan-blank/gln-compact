import GaussianModel.MaassForms.HardSubspace.Permutations.WalshTests

noncomputable section
namespace Maass.HardSubspace₂.Permutations
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Finset
open scoped BigOperators
variable {K : Lin} [Tensor K] {ι κ M : Type} [Fintype ι] [Fintype κ] [Fintype M] {Φ : K.Sub (ι ⊕ Unit)}

theorem exists_packed (h : IsPacking Φ) : ∃ Q : Partition K ι, (∀ A, span Q A = pack Φ (rows K A)) ∧
    ∀ A X, CutBy A X → proj Q A ∈ keeps (pack Φ X) := by
  classical
  have s (s : Finset ι) : (s.sup fun a => pack Φ (rows K {a})) = pack Φ (rows K s) ∧
      ∑ a ∈ s, rk (pack Φ (rows K {a})) = rk (pack Φ (rows K s)) := by
    induction s using Finset.induction with
    | empty => have : rows K (∅ : Set ι) = ⊥ := by ext; simp [funext_iff]
               simp [this, h.packs.pack_bot, rk_bot]
    | insert a s n ih =>
      have u : rows K ↑(insert a s) = rows K {a} ⊔ rows K s := le_antisymm (fun x m => Lin.Sub.mem_sup.2
        ⟨Set.indicator {a} x, by simp +contextual, Set.indicator {a}ᶜ x, by simp_all, Set.indicator_self_add_compl ..⟩)
        (sup_le (fun x => by simp +contextual) fun x => by simp +contextual)
      have d : rows K {a} ⊓ rows K s = ⊥ := eq_bot_iff.2 fun x => by simp [funext_iff]; grind
      have i A : Indep (rows K (ι := ι) A) (packBase Φ) := (Apart _).comap (Class.bot _)
      rw [sup_insert, sum_insert n, ih.1, ih.2, u, h.packs.pack_sup (i _) (i _), ← rk_sup_add_inf, ← h.packs.pack_inf, d]
      simp [h.packs.pack_bot]
  have t : rows K (.univ : Set ι) = ⊤ := by ext; simp
  let Q : Partition K ι := ⟨fun a => pack Φ (rows K {a}), by simp [s, t, h.packs.pack_top], by simp [s, t, h.packs.pack_top]⟩
  have e A : span Q A = pack Φ (rows K A) := (s _).1.trans (by simp)
  refine ⟨Q, e, fun A X c v m => ?_⟩
  obtain ⟨x, m, r⟩ := mem_pack.1 (mem_elements₃.1 m)
  obtain ⟨y, k⟩ := (h.packs.source (A.indicator x)).2 <| Lin.Sub.mem_pow.2 fun a => by
    by_cases n : a ∈ A <;> simp [n, Lin.Sub.mem_pow.1 ((h.packs.source x).1 ⟨_, r⟩) a]
  rw [(proj_eq_iff Q (w := y ())).2]; · exact mem_pack.2 ⟨_, c x m, k⟩
  rw [e, e]; refine ⟨mem_pack.2 ⟨_, by simp +contextual, k⟩, mem_pack.2 ⟨x - A.indicator x, by simp +contextual, ?_⟩⟩
  convert sub_mem r k; ext (_ | _) <;> rfl

def Near (c ε : ℝ) (n : ℕ) (Q : Partition K ι) (X : K.Sub Unit) (f : κ → ι → M) : Prop :=
  ∃ B : κ → K.Sub Unit, (∀ k, SplitsBy Q (f k) (B k)) ∧ Small c ε n (Fintype.card κ * Fintype.card M) (𝔼 k, dist X (B k))

end Maass.HardSubspace₂.Permutations
