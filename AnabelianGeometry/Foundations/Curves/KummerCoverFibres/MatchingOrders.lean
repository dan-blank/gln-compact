import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.RiemannRochSpace

namespace PadicSections
namespace G

open PadicSections.B

variable {k L k' L' L₁ L₁' : Type} [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
  [Algebra k' L'] [Field L₁] [Field L₁'] [Algebra L L₁] [Algebra L' L₁'] [Algebra k L₁]
  [Algebra k' L₁'] [IsScalarTower k L L₁] [IsScalarTower k' L' L₁']

structure KummerCoverMatchHypotheses (l : ℕ) (be : HPlace k L ≃ HPlace k' L') (be₁ : HPlace k L₁ ≃ HPlace k' L₁')
    (h : L) (E : HDiv k L) (h' : L') (y : L₁) (y' : L₁') : Prop where
  prime : l.Prime
  lk : (l : k) ≠ 0
  lk' : (l : k') ≠ 0
  u : ∀ V : HPlace k L, ∃ t : L, IsUnif V t
  u' : ∀ V : HPlace k' L', ∃ t : L', IsUnif V t
  u₁ : ∀ W : HPlace k L₁, ∃ t : L₁, IsUnif W t
  u₁' : ∀ W : HPlace k' L₁', ∃ t : L₁', IsUnif W t
  dv : ∀ x : L, x ≠ 0 → ∃ D : HDiv k L, IsDivOf k L x D
  dv' : ∀ x : L', x ≠ 0 → ∃ D : HDiv k' L', IsDivOf k' L' x D
  dv₁ : ∀ x : L₁, x ≠ 0 → ∃ D : HDiv k L₁, IsDivOf k L₁ x D
  dv₁' : ∀ x : L₁', x ≠ 0 → ∃ D : HDiv k' L₁', IsDivOf k' L₁' x D
  deg₁ : ∀ W : HPlace k L₁, W.deg = 1
  deg₁' : ∀ W : HPlace k' L₁', W.deg = 1
  L0₁ : Module.finrank k (LSp (0 : HDiv k L₁)) = 1
  L0₁' : Module.finrank k' (LSp (0 : HDiv k' L₁')) = 1
  ne : Nonempty (HPlace k L)
  ne' : Nonempty (HPlace k' L')
  hE : IsDivOf k L h E
  hE' : IsDivOf k' L' h' (DivisorPushforward be E)
  red : IsReducedDivisor E
  E0 : E ≠ 0
  hy : y ^ l = algebraMap L L₁ h
  hy' : y' ^ l = algebraMap L' L₁' h'
  dim : Module.finrank L L₁ = l
  dim' : Module.finrank L' L₁' = l
  placeLiesOverIff : ∀ (V : HPlace k L) (W : HPlace k L₁), PlaceLiesOver₂ W V ↔ PlaceLiesOver₂ (be₁ W) (be V)
  principal_iff_push : ∀ D : HDiv k L₁, D ∈ Prin k L₁ ↔ DivisorPushforward be₁ D ∈ Prin k' L₁'

theorem divisorPushforward_apply (be : HPlace k L ≃ HPlace k' L') (D : HDiv k L) (V : HPlace k L) :
    DivisorPushforward be D (be V) = D V := by
  simp only [DivisorPushforward, Finsupp.mapDomain.addMonoidHom_apply]
  exact Finsupp.mapDomain_apply_of_injective be.injective D V

theorem isReducedDivisor_divisorPushforward {be : HPlace k L ≃ HPlace k' L'} {E : HDiv k L} (hE : IsReducedDivisor E) :
    IsReducedDivisor (DivisorPushforward be E) := fun V' => by
  rw [← be.apply_symm_apply V', divisorPushforward_apply]; exact hE _

theorem divisorPushforward_ne_zero {be : HPlace k L ≃ HPlace k' L'} {E : HDiv k L} (hE : E ≠ 0) :
    DivisorPushforward be E ≠ 0 := fun h0 => hE (by
  ext V; rw [← divisorPushforward_apply be E V, h0]; rfl)


section H

variable {l : ℕ} {be : HPlace k L ≃ HPlace k' L'} {be₁ : HPlace k L₁ ≃ HPlace k' L₁'} {h : L}
  {E : HDiv k L} {h' : L'} {y : L₁} {y' : L₁'}

theorem KummerCoverMatchHypotheses.hf (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : ∀ b : L, b ^ l ≠ h :=
  pow_ne_of_reduced_divisor H.u H.dv H.prime H.hE H.red H.E0

theorem KummerCoverMatchHypotheses.hf' (H : KummerCoverMatchHypotheses l be be₁ h E h' y y') : ∀ b : L', b ^ l ≠ h' :=
  pow_ne_of_reduced_divisor H.u' H.dv' H.prime H.hE' (isReducedDivisor_divisorPushforward H.red) (divisorPushforward_ne_zero H.E0)

end H

end G
end PadicSections
