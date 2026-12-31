import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.HomogeneousParts

namespace PadicSections
namespace B
namespace NormalFormDepthZero

open HomogeneousParts

theorem ofAdd_quotient_mk_eq_one_iff {M : Type} [AddCommGroup M] (S : AddSubgroup M) (x : M) :
    Multiplicative.ofAdd (QuotientAddGroup.mk x : M ⧸ S) = 1 ↔ x ∈ S := by
  rw [ofAdd_eq_one, QuotientAddGroup.eq_zero_iff]

section Grp
variable {p w₁ r v j : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem D_mul (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (g h : G) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) :
    δ.D v j (s.u (g * h)) (s.a (g * h)) y -
      (δ.D v j (s.u g) (s.a g) y + δ.D v j (s.u h) (s.a h) y) ∈ Fil p Λ.wt (n + v + r) := by
  rw [D_lin]
  refine D_small δ hv _ _ (fun k => ?_) (fun e e' => ?_) n y hy
  · simpa using s.u_mul g h k
  · have h1 := s.a_mul g h e e'
    simpa [Fin.sum_univ_two] using h1

noncomputable def thH (s : PencilAction Φ δ v j G α) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) :
    G →* Multiplicative (WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd
      (QuotientAddGroup.mk (Φ.sg N (c g)) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)))
    (fun g h => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg _ ((QuotientAddGroup.eq_iff_sub_mem).2
        (cocycleSymbolAdditive_holds p w₁ r v j Λ F Φ δ G α s hrv c hc N hN hcN g h)))

noncomputable def LeadingClassHom (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) : G →* Multiplicative (WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)) :=
  MonoidHom.mk' (fun g => Multiplicative.ofAdd
      (QuotientAddGroup.mk (δ.D v j (s.u g) (s.a g) y) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)))
    (fun g h => by
      rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
      exact congrArg _ ((QuotientAddGroup.eq_iff_sub_mem).2 (D_mul s hv g h n y hy)))

def VanishingSymbolElements (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) : Subgroup G where
  carrier := {h | thH s hrv c hc N hN hcN h = 1 ∧ ∀ n (hn : w₁ ≤ n ∧ n ≤ N) (f : F)
      (hf : f ∈ Φ.S n), LeadingClassHom s hv n (Φ.sg n f) (Φ.auxElement_mem n hn.1 f hf) h = 1}
  mul_mem' := fun {a b} ha hb => ⟨by rw [map_mul, ha.1, hb.1, one_mul],
    fun n hn f hf => by rw [map_mul, ha.2 n hn f hf, hb.2 n hn f hf, one_mul]⟩
  one_mem' := ⟨map_one _, fun _ _ _ _ => map_one _⟩
  inv_mem' := fun {a} ha => ⟨by rw [map_inv, ha.1, inv_one],
    fun n hn f hf => by rw [map_inv, ha.2 n hn f hf, inv_one]⟩

end Grp

section Main
variable {p w₁ r v j : ℕ} [Fact p.Prime] {Λ : WeightedWordData p w₁} {F : Type} [Group F]
  {Φ : WordSymbolFiltration Λ r F} {δ : WordDerivationPair Λ r} {G : Type} [Group G] {α : G →* MulAut F}

theorem cocycleSymbolHom_apply (s : PencilAction Φ δ v j G α) (hrv : r ≤ v) (c : G → F) (hc : IsCocycle α c)
    (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) (g : G) :
    thH s hrv c hc N hN hcN g = Multiplicative.ofAdd
      (QuotientAddGroup.mk (Φ.sg N (c g)) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (N + r)) := rfl

theorem leadingClassHom_apply (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (n : ℕ) (y : WordCombination₃ Λ.E)
    (hy : y ∈ Fil p Λ.wt n) (g : G) : LeadingClassHom s hv n y hy g = Multiplicative.ofAdd
      (QuotientAddGroup.mk (δ.D v j (s.u g) (s.a g) y) : WordCombination₃ Λ.E ⧸ Fil p Λ.wt (n + v + r)) := rfl

theorem mem_Hs (s : PencilAction Φ δ v j G α) (hv : v = w₁ + j) (hrv : r ≤ v) (c : G → F)
    (hc : IsCocycle α c) (N : ℕ) (hN : w₁ ≤ N) (hcN : ∀ g, c g ∈ Φ.S N) (h : G) :
    h ∈ VanishingSymbolElements s hv hrv c hc N hN hcN ↔ (Φ.sg N (c h) ∈ Fil p Λ.wt (N + r) ∧
      ∀ n, w₁ ≤ n → n ≤ N → ∀ f ∈ Φ.S n,
        δ.D v j (s.u h) (s.a h) (Φ.sg n f) ∈ Fil p Λ.wt (n + v + r)) := by
  show (thH s hrv c hc N hN hcN h = 1 ∧ ∀ n (hn : w₁ ≤ n ∧ n ≤ N) (f : F)
      (hf : f ∈ Φ.S n), LeadingClassHom s hv n (Φ.sg n f) (Φ.auxElement_mem n hn.1 f hf) h = 1) ↔ _
  simp only [cocycleSymbolHom_apply, leadingClassHom_apply, ofAdd_quotient_mk_eq_one_iff]
  exact ⟨fun h => ⟨h.1, fun n h1 h2 f hf => h.2 n ⟨h1, h2⟩ f hf⟩,
    fun h => ⟨h.1, fun n hn f hf => h.2 n hn.1 hn.2 f hf⟩⟩

end Main

end NormalFormDepthZero

end B
end PadicSections
