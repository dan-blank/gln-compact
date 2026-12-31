import GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius
import GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace QuaternionForms.Modular
open GaussianFoundations.Motives NumberField Filter Topology
open scoped NNReal Pointwise

def embed : Qbar →+* ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)

theorem exists_embed {z : ℂ} (h : IsAlgebraic ℚ z) : ∃ x, embed x = z :=
  (IsAlgClosed.splits ((minpoly ℚ z).map (algebraMap ℚ Qbar))).mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero h.isIntegral))
    (by rw [Polynomial.map_map, Subsingleton.elim (embed.comp _) (algebraMap ℚ ℂ)]; simp)

theorem exists_extend (g : GalQ) : ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (embed x) = embed (g x) := by
  obtain ⟨τ, h⟩ := GaussianFoundations.SlidingFunctions.Relations.exists_extension _ (embed.rangeRestrictFieldEquiv.symm.trans (g.toRingEquiv.trans embed.rangeRestrictFieldEquiv))
  exact ⟨τ, fun x => by simpa using h (embed.rangeRestrictFieldEquiv x)⟩

def extend (g : GalQ) : ℂ →+* ℂ := (exists_extend g).choose

@[simp] theorem extend_embed (g : GalQ) (x : Qbar) : extend g (embed x) = embed (g x) := (exists_extend g).choose_spec x

theorem val_integer (v : Valuation Qbar ℝ≥0) (x : 𝓞 Qbar) : v x ≤ 1 := (Valuation.integer.integers v).mem_of_integral x.isIntegral_coe.tower_top

def centre (v : Valuation Qbar ℝ≥0) : Ideal (𝓞 Qbar) :=
  (IsLocalRing.maximalIdeal v.valuationSubring).comap ((algebraMap (𝓞 Qbar) Qbar).codRestrict v.valuationSubring (val_integer v))

instance (v) : (centre v).IsPrime := Ideal.comap_isPrime _ _

variable {p : ℕ} (hp : p.Prime)
include hp

end QuaternionForms.Modular
