import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LocalDuality.Exponential
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDuality.Defs
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Unit.Main
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
noncomputable section
namespace ArtinSoluble.C.Loc10
open PadicHodge (Qp Γ epsL)
open Rec IsLocalRing FamDual Filter
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] (A : Ab K 𝒢) (z : P.Roots p) (U : Unif p K) (a b : 𝒢)

variable {A} in
lemma isChar {χ : Rec.Char p 𝒢} {μ : Γ p → (Qp p)ˣ} (h : ∀ g : K.fixingSubgroup, μ g = χ (A.gal g)) : P.IsChar K.fixingSubgroup μ :=
  ⟨fun a x b y => (h (⟨a, x⟩ * ⟨b, y⟩)).trans (by rw [map_mul, map_mul, ← h, ← h]), continuousOn_iff_continuous_restrict.2
    ((Units.continuous_val.comp (χ.comp A.gal).continuous).congr fun g => congrArg Units.val (h g).symm)⟩

variable {A z} in
theorem IsLoc.exp {χ μ k s h} (hμ : IsLoc A χ μ) (hk : HasIntegerWeights ((A.eps / χ).on A.art) k) :
    IsExp K z (A.toGal (A.eps / χ)) s (k (Rec.emb K s)) h → IsLoc A (A.eps / χ) (epsL / μ) ∧
      ∃ c Ω, IsExpAt z K.fixingSubgroup (epsL / μ) s c Ω ∧ ∀ g : K.fixingSubgroup, h g = c g / Ω := by
  rintro ⟨-, μ', c, Ω, hμ', w, e, hc⟩
  have dμ (g : K.fixingSubgroup) : (epsL / μ : Γ p → (Qp p)ˣ) g = (A.eps / χ) (A.gal g) := by rw [Pi.div_apply, hμ, ← A.eps_gal]; rfl
  have e : IsExpAt z K.fixingSubgroup (epsL / μ) s c Ω := by
    obtain ⟨j, n, x, y, e1, e2, e3, e4, e5, e6, e7⟩ := e
    refine ⟨j, n, x, y, e1, by rw [(A.hasWts_iff dμ).1 hk, ← w, e2], e3, e4, e5, e6, fun g m => ?_⟩
    rw [← e7 g m, hμ', dμ ⟨g, m⟩, Ab.toGal, dif_pos m]
  exact ⟨dμ, c, Ω, e, fun g => hc g g.2⟩

end ArtinSoluble.C.Loc10
