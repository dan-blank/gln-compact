import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.Reciprocity
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.RestrictedRamification
open NumberField MulAction Multiplicative ProPGrothendieck.MeasureValuedCocycles
open scoped Pointwise nonZeroDivisors
variable {m n : ℕ} {F N : Type} [Field F] [NumberField F] [Field N] [Algebra F N] {e : Multiplicative (ZMod n) →* Nˣ} {d d' : Ideal (𝓞 F) → Multiplicative (ZMod n)}
variable (m e d) in
def clR (σ : N → N) : Prop := ∀ ν I y, IsPrimeToPart m ν I → y ^ n = algebraMap F N ν → σ y = e (om d I) * y
variable (n) in
def clL (γ : N → N) (v : Ideal (𝓞 F)) : Prop := ∃ r, ∀ ν : 𝓞 F, ν - 1 ∈ v ^ r → ∀ y, y ^ n = algebraMap F N ν → γ y = y
variable [IsAlgClosed N] (m0 : m ≠ 0) (n0 : n ≠ 0) {γ γ' : N ≃ₐ[F] N} {v v' : Ideal (𝓞 F)} {T} (pv : IsPlaceOver₃ m v) (pv' : IsPlaceOver₃ m v') (h : clL n γ v) (h' : clL n γ' v') (k : clR m e d ⇑(γ'⁻¹ * γ))
include n0 pv pv' h h' k m0
end ProPGrothendieck.RestrictedRamification
