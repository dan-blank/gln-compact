import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LocalTheorem
import AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.TopExteriorPower

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField

example : (∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (K Ω : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    (L : IntermediateField K Ω) (C : Set (ValuationSubring L)), Cv L C → p ≠ 2 →
    ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] (φ : (Ω ≃ₐ[L] Ω) →* E), Continuous φ →
    IsOpen (Set.range φ) → (∀ s : Ge L, s ∈ MaxProPUnramifiedKernel L C p → s.1 ∈ φ.ker) →
    ∀ (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (a : Fin r → Q),
    IsFreeProPOn₃ p a → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → ∀ j : Q →* E, Function.Injective j → Continuous j →
    j.range.Normal → j.range ⊔ φ.range = ⊤ → j.range.comap φ = Ge L → (∀ N : OpenSubgroup Q, ∃ (O : Subgroup Q) (w : ℕ),
      O ≤ N.toSubgroup ∧ IsOpen (O : Set Q) ∧ (O.map j).Normal ∧ rk O r < 2 * w ∧ ActsOnTopPowerByCyclotomicPower p r j φ (fun _ => True) O w) →
    ∀ (F : Type) [Field F] [Algebra ℚ_[p] F], (⊤ : IntermediateField ℚ_[p] F).FG → (K →+* F) → Ce p j φ) ↔ SubPadicFreeCriterion :=
  ⟨fun H p _ K Ω Q E _ _ _ _ _ L C _ _ _ _ _ _ _ _ _ r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨F, _, _, h, ⟨i⟩⟩ hd =>
    H p r K Ω L C hc h2 E φ f1 f2 f3 Q a hF hP j j2 j1 j3 e1 e2 ((iff_exists_open_actsOnTopPowerByCyclotomicPower ..).1 hd) F h i,
   fun H p _ r K Ω _ _ _ _ _ L C hc h2 E _ _ _ _ φ f1 f2 f3 Q _ _ _ _ _ a hF hP j j2 j1 j3 e1 e2 hd F _ _ h i =>
    H p K Ω Q E L C r a j φ h2 hc hF hP j1 j2 j3 f1 e1 e2 f2 f3 ⟨F, _, _, h, ⟨i⟩⟩ ((iff_exists_open_actsOnTopPowerByCyclotomicPower ..).2 hd)⟩

end ProPGrothendieck.FreeGroupTowers
