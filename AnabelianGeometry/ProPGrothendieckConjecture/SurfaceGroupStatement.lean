import AnabelianGeometry.ProPGrothendieckConjecture.UnramifiedQuotientStatement

noncomputable section
namespace ProPGrothendieck
section
variable {K Ω Q : Type} [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) (P : Set ℕ) [Group Q] [TopologicalSpace Q] {g : ℕ}
def SfS (a b : Fin g → Q) : Prop := 2 ≤ g ∧ rel a b = 1 ∧ ∀ (G : Type) [Group G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) →
  ∀ α β : Fin g → G, rel α β = 1 → ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ a = α ∧ t ∘ b = β
def CoS (h : Ge L →* Q) : Prop := ∃! M : IntermediateField K Ω, M ≤ L ∧ Algebra.trdeg K M = 1 ∧ ∃ i : Ge M →* Q, i.ker = NuS M ∅ P ∧
  ∀ (s : Ge L) (t : Ge M), (∀ x, t.1 x = s.1 x) → i t = h s
end
def ForallProSigmaSurfaceQuotients (T : ∀ (p : ℕ) [Fact p.Prime] (_ : Set ℕ) (K Ω Q : Type) [Field K] [Field Ω] [Algebra K Ω] (L : IntermediateField K Ω) [Group Q]
    [TopologicalSpace Q] (g : ℕ), (Fin g → Q) → (Fin g → Q) → (Ge L →* Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (P : Set ℕ) (K Ω Q : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) C
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (g : ℕ) (a b : Fin g → Q) (h : Ge L →* Q),
    p ≠ 2 → p ∈ P → Cv L C → SfS P a b → Continuous h → Function.Surjective h → NuS L C P ≤ h.ker → (h.ker.map (Ge L).subtype).Normal →
    T p P K Ω Q L g a b h
def PS : Prop := ForallProSigmaSurfaceQuotients fun p _ P K Ω _ _ _ _ L _ _ _ a b h => IsSubPadic p K →
  (∃ U : OpenSubgroup (Ω ≃ₐ[L] Ω), ∀ s ∈ U, ActsOnSecondHomologyBy₂ L p a b h s (cyclotomicCharacter Ω p s.toRingEquiv : ℤ_[p]ˣ)) → CoS L P h
end ProPGrothendieck
