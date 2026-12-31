import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.WeightUnderLifts

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb)
section
variable (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (r : ℕ)
  (K : Type) [Field K] [Algebra K k]
example : (∀ (T : BranchedGaloisCover k G) (A : Set (Subgroup G × ℕ)), IsSubPadic p K → Fr p G r →
    T.SmallAutomorphismsLiftToTowers p T K (fun u κ => ∀ a ∈ A, ∃ y : ℤ_[p], y ^ (p - 1) = (u : ℤ_[p]) ^ (a.2 * (p - 1)) ∧ ActsOnExteriorPowerBy p a.1 (a.1.index * (r - 1) + 1) κ y) →
    (∀ N : OpenSubgroup G, ∃ a ∈ A, a.1.Normal ∧ IsOpen (a.1 : Set G) ∧ a.1 ≤ N ∧ a.1.index * (r - 1) + 2 ≤ 2 * a.2) →
    ∃ (T1 : BranchedGaloisCover k G) (θ : T1.KK →ₐ[k] T.KK), T1.Mor T θ ∧ Max T1 r) ↔ SubPadicFreeTowerProperty p k G r K := by
  constructor
  · intro h hF hK T P c s
    obtain ⟨T1, θ, a, b⟩ := h T {a | P a.1 a.2} hK hF (by simpa only [Set.mem_ofPred_eq, Prod.forall, pow_mul, and_comm] using s) fun N => by
      obtain ⟨V, l, o, n, w, x, y⟩ := c N N.isOpen
      exact ⟨(V, w), y, n, o, l, x⟩
    exact ⟨_, T1, θ, b, a, rfl⟩
  · intro h T A hK hF s c
    obtain ⟨_, T1, θ, b, a, -⟩ := h hF hK T (fun V w => (V, w) ∈ A) (fun N o => by
      obtain ⟨a, y, n, o, l, x⟩ := c ⟨N, o⟩
      exact ⟨a.1, l, o, n, a.2, x, y⟩) (by simpa only [Prod.forall, pow_mul, and_comm] using s)
    exact ⟨T1, θ, a, b⟩
end

end ProPGrothendieck.FreeGroupTowers
