import GaussianModel.AllRanks.ModeratePlaces.Main
import GaussianModel.AllRanks.Chain.Structure
import GaussianModel.AllRanks.VarietyProperties.FarPlaceLattice
import GaussianModel.AllRanks.VarietyProperties.Positivity

noncomputable section

namespace Grand.Place
open GaussianFoundations Maass Filter Topology MeasureTheory Toric Finset FarHeightComposite
open Lower (cube)
open Chow (of)
open Limit.Build (HasOrder maj)
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n]

def NullOnFibres (Y : Numbers (Exponent n) (2 * frank n)) (D : ℕ → Val (Exponent n) → ℝ) : Prop := ∀ Z (a : ℝ) H, IsPolytope Z →
  (∀ c : Chain n, Z c.val = a * c.z) → IsPolytope H → Tendsto (fun j => Y.num (of Z * of (D j) * of H ^ (2 * frank n - 2))) atTop (𝓝 0)

variable [NeZero n] {𝓖 : Setting L n}

variable (𝓖) in
theorem _root_.Grand.Setting.isPositive : ∀ᶠ s in atTop, Export.IsPositive (numbers 𝓖) s := Export.isPositive (seesChains (Value.hasChains 𝓖))

variable (two : 2 ≤ frank n)
include two

theorem NullOnFibres.smul {D} (h : NullOnFibres (numbers 𝓖) D) (t : ∀ j, IsToric (D j)) {g} (m : g ∈ linearGL n) :
    NullOnFibres (numbers 𝓖) fun j G => D j (G.comp (DistribSMul.toAddMonoidHom (Exponent n) g⁻¹)) := fun Z a H z e p => by
  let f := DistribSMul.toAddMonoidHom (Exponent n) g
  have act (x) : (numbers 𝓖).num (Chow.map f x) = 𝔸.absDet g ^ frank n * (numbers 𝓖).num x := by
    simp only [numbers, Numbers.comap_num, ← 𝓖.num_map two m, ← AlgHom.comp_apply, ← Chow.map_comp]
    exact congrArg (fun f => 𝓖.numbers.num (Chow.map f _)) (AddMonoidHom.ext (by simp [f]))
  have move (c : Chain n) : c.val.comp f = (g⁻¹ • c).val := AddMonoidHom.ext fun φ => by rw [Chain.smul_val, inv_inv]; rfl
  have back (G : Val (Exponent n)) : (G.comp f).comp (DistribSMul.toAddMonoidHom (Exponent n) g⁻¹) = G := AddMonoidHom.ext (by simp [f])
  have lim := (h _ a _ (z.comp f) (fun c => by simp only [move, e, Chain.smul_z]) (p.comp f)).const_mul (𝔸.absDet g ^ frank n)⁻¹
  rw [mul_zero] at lim
  refine lim.congr fun j => ?_
  rw [inv_mul_eq_iff_eq_mul₀ (pow_pos (𝔸.absDet_pos g) _).ne', ← act]
  simp only [map_mul, map_pow, Chow.map_of _ z.toric, Chow.map_of _ p.toric, Chow.map_of _ ((t j).comp _), back]

variable (𝓖)

end Grand.Place
