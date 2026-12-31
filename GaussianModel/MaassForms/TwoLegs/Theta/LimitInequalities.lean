import GaussianModel.MaassForms.TwoLegs.Theta.PointsToDivisors
import GaussianModel.MaassForms.RichFields.Ultraproduct
import GaussianModel.MaassForms.RichFields.Point

noncomputable section
namespace Maass.Legs.Theta
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L k : Lin} [World L] [Tensor k] {𝓜 : Matrices τ F Adic.Admissible L} {𝒱 : Ultrafilter ℕ}
  (hat : Point (FieldUltrapower 𝒱 L) k) {A B : ℕ → L.Sub Unit} {R W : Set Site}

def red (A : ℕ → L.Sub Unit) : k.Sub Unit := hat (ulim 𝒱 A)

theorem tendsto_rk_red (A) : Tendsto (fun m => rk (A m)) 𝒱 (𝓝 (rk (red hat A))) := by simpa [red] using tendsto_rk_ultralimit 𝒱 A

variable {hat}

theorem red_mono (h : ∀ᶠ m in 𝒱, A m ≤ B m) : red hat A ≤ red hat B := hat.mono (ultralimit_mono₄ h)

theorem red_sup (a : ∀ᶠ m in 𝒱, On R (A m)) (b : ∀ᶠ m in 𝒱, On Rᶜ (B m)) : red hat A ⊔ red hat B = red hat fun m => A m ⊔ B m := by
  unfold red; rw [ultralimit_sup, hat.map_sup_of_indep (by sites [on_ultralimit a, on_ultralimit b])]

variable (hat) (E : ExactLine 𝓜) {P : ℕ → Polys 𝓜} {X : ℕ → Marked F L} {s w M c : ℝ} (sub : ∀ m, (P m).sites ⊆ W)
include E sub

theorem red_sols_le {d : ℕ → F →₀ ℝ} {Y} (p : ∀ m, 0 ≤ d m) (y : On Wᶜ Y) (h : ∀ m a, d m a ≠ 0 → d m a ≤ s ∧ X m a = Y) :
    (red hat fun m => (P m).sols (X m) s) ≤ (red hat fun m => (P m).K (d m)) ⊔ red hat fun _ => Y := by
  rw [red_sup (.of_forall fun m => On.mono (E.on_K ..) (sub m)) (.of_forall fun _ => y)]
  exact red_mono (.of_forall fun m => sols_le E _ (p m) (by sites [sub m]) (h m))

end Maass.Legs.Theta
