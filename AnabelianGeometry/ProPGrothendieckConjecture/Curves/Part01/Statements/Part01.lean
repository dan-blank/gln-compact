import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
open scoped Pointwise
def Kv {F : Type} [Field F] (σ : RingAut F) (V : ValuationSubring F) : Prop := ∀ a, σ a ∈ V ↔ a ∈ V
def IsUnramifiedOverLayer {p : ℕ} [Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (O : Subgroup Y.Q) (y : T.KK) : Prop := ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ d ∈ O, Kv (T.af d) V → T.af d y = y
def A0 : Prop := ForAllCoverLayers fun p _ _ T v _ x O L => ∀ (ζ : Qb p) y W, IsPrimitiveRoot ζ p → y ≠ 0 → y ^ p ∈ L → IsSpecialFibrePoint₂ p v W → (∀ V, PlaceLiesInResidueDisc L x W V → ∀ d ∈ O, Kv (T.af d) V → T.af d y = y) → ∃ g ∈ L, ∃ G ∈ ModelLocalRing L x W, ∃ η : Qb p, y ^ p = g ^ p * (1 + η ^ p • G) ∧ W.valuation (1 + η ^ p • G) = 1 ∧
  (η = ζ - 1 ∨ ‖ζ - 1‖ < ‖η‖ ∧ ‖η‖ ≤ 1 ∧ CurveTowers.F.ResidueNotPthPower v L G)
def B0 : Prop := ForAllCoverLayers fun p _ _ T v D x O L => ∀ y W V s, ∀ d ∈ O, y ^ p ∈ L → IsSpecialFibrePoint₂ p v W → IsParameterAt L W s → PlaceLiesInResidueDisc L x W V → Kv (T.af d) V → T.af d y ≠ y →
  (∀ V', PlaceLiesInResidueDisc L x W V' → (∀ a ∈ L, a ∈ V' ↔ a ∈ V) ∨ ∀ d ∈ O, Kv (T.af d) V' → T.af d y = y) → W.valuation (p * D y / y / D s * s) = 1
section
variable {p : ℕ} [Fact p.Prime] {Y Y' : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (x : T.KK) {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
def cu (i : Fin (r + 1)) (q : Y.Q) : Y.Q := q * S.c i (ofAdd 1) * q⁻¹
def MarkPowerSubgroup (a : ℕ) : Subgroup Y.Q := (Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1) ^ p ^ a)).topologicalClosure
def IsKernelFixedSubtower (π : Y.Q →* Y'.Q) (T' : BranchedGaloisCover (Qb p) Y'.Q) (ι : T'.KK →ₐ[Qb p] T.KK) : Prop := Continuous π ∧ Function.Surjective π ∧ ι.fieldRange = fx (Qb p) T.af π.ker ∧ ∀ d a, ι (T'.af (π d) a) = T.af d (ι a)
end
def ClassesWithTwoPoles : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : Su p) r (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) (U : OpenSubgroup Y.Q), EveryClassIsNormBelow (Y := Y) ⊤ ∧ ((∀ i q, cu S i q ∈ U) → (∀ l : U.toSubgroup →* Multiplicative (ZMod p), Continuous l →
  ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ d, PadicInt.toZMod (e d).toAdd = (l d).toAdd ∧ (l d = 1 → ∀ i q, d = cu S i q → e d = 1)) ∧ ∀ i q j o, ¬ (i = j ∧ q * o⁻¹ ∈ U) →
    ∃ e : U.toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ ∀ k s (d : U.toSubgroup), d = cu S k s → (k = i ∧ s * q⁻¹ ∈ U → e d = ofAdd 1) ∧ (¬ (k = i ∧ s * q⁻¹ ∈ U) → ¬ (k = j ∧ s * o⁻¹ ∈ U) → e d = 1))
end ProPGrothendieck.CurveTowers.A.P
