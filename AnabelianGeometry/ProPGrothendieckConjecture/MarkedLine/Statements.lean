import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.Part07

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
def ForallProPGroups (p : ℕ) (T : ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q], Prop) : Prop :=
  ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q], (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T Q
def PW : Prop := ∀ (p : ℕ) [Fact p.Prime], ForallProPGroups p fun Q _ _ _ => ∃ pw : Q → ℤ_[p] → Q, Continuous (Function.uncurry pw) ∧ (∀ y u w, IsPadicPower₅ p y u w ↔ w = pw y u) ∧
  ∀ y, Set.range (pw y) = (Subgroup.zpowers y).topologicalClosure ∧ (∀ m : ℤ, pw y m = y ^ m) ∧ ∀ a b, pw y (a + b) = pw y a * pw y b ∧ pw y (a * b) = pw (pw y a) b
def MovesRootsByKummerValue (p : ℕ) [Fact p.Prime] {Ω : Type} [Field Ω] (ζ : ℕ → Ω) (t : ℤ_[p]) (s : Ω → Ω) (f : Ω) : Prop := ∀ m r, r ^ p ^ m = f → s r = ζ m ^ (PadicInt.toZModPow m t).val * r
def CompatibleRootsOfUnityExist₃ : Prop := ∀ (p : ℕ) [Fact p.Prime] (κ : Type) [Field κ] [CharZero κ] [IsAlgClosed κ], (∃ ζ : ℕ → κ, IsCompatiblePrimitiveRootSystem₄ p ζ) ∧ ∀ ζ : ℕ → κ, IsCompatiblePrimitiveRootSystem₄ p ζ →
  (∀ m, ζ m ^ (PadicInt.toZModPow m (1 : ℤ_[p])).val = ζ m) ∧
  (∀ m (a b : ℤ_[p]), ζ m ^ (PadicInt.toZModPow m (a + b)).val = ζ m ^ (PadicInt.toZModPow m a).val * ζ m ^ (PadicInt.toZModPow m b).val ∧
    ζ m ^ (PadicInt.toZModPow m (a * b)).val = (ζ m ^ (PadicInt.toZModPow m a).val) ^ (PadicInt.toZModPow m b).val) ∧
  (∀ ξ : ℕ → κ, ξ 0 = 1 → (∀ m, ξ (m + 1) ^ p = ξ m) → ∃! t : ℤ_[p], ∀ m, ξ m = ζ m ^ (PadicInt.toZModPow m t).val) ∧
  (∀ t : ℤ_[p], IsCompatiblePrimitiveRootSystem₄ p (fun m => ζ m ^ (PadicInt.toZModPow m t).val) ↔ IsUnit t) ∧
  ∀ (k : Type) [Field k] [Algebra k κ] (σ : κ ≃ₐ[k] κ) m, σ (ζ m) = ζ m ^ (PadicInt.toZModPow m (ck p σ)).val
def KummerCharactersInertiaOnLine : Prop := ∀ (p : ℕ) [Fact p.Prime] (k Ω : Type) [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (M : IntermediateField k Ω) [Algebra.IsAlgebraic M Ω] (z : M) (ζ : ℕ → Ω),
  k⟮z.1⟯ = M → Transcendental k z → IsCompatiblePrimitiveRootSystem₄ p ζ → (∀ f : Ω, f ≠ 0 → (∀ s : Ge M, s.1 f = f) → ∃ l : Ge M →* Multiplicative ℤ_[p], Continuous l ∧ (∀ s t, MovesRootsByKummerValue p ζ t s.1 f ↔ t = (l s).toAdd) ∧
    ∀ V, IsPlaceTrivialOnConstants k V → V.valuation f = 1 → ∀ s : Ge M, FinitelyGeneratedFields.In V s.1 → l s = 1) ∧
  (∀ V, IsPlaceTrivialOnConstants k V → (∀ y ∈ V, ∃ c, IsAlgebraic k c ∧ V.valuation (y - c) < 1) ∧ ∀ s : Ge M, (∀ y, s.1 y ∈ V ↔ y ∈ V) ↔ FinitelyGeneratedFields.In V s.1) ∧
  ∀ a : Ω, IsAlgebraic k a → (∃ V, IsPlaceTrivialOnConstants k V ∧ V.valuation (z - a) < 1) ∧ ∀ V, IsPlaceTrivialOnConstants k V → V.valuation (z - a) < 1 →
    (∀ V', IsPlaceTrivialOnConstants k V' → V'.valuation (z - a) < 1 → ∃ g : Ge M, ∀ y, g.1 y ∈ V' ↔ y ∈ V) ∧ (∀ t, ∃ s : Ge M, FinitelyGeneratedFields.In V s.1 ∧ MovesRootsByKummerValue p ζ t s.1 (z - a)) ∧
    ForallProPGroups p fun Q _ _ _ => ∀ h : Ge M →* Q, Continuous h → ∀ (s s' : Ge M) t, FinitelyGeneratedFields.In V s.1 → FinitelyGeneratedFields.In V s'.1 → MovesRootsByKummerValue p ζ 1 s.1 (z - a) → MovesRootsByKummerValue p ζ t s'.1 (z - a) → IsPadicPower₅ p (h s) t (h s')
end ProPGrothendieck.MarkedLine
