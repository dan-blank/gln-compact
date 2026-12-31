import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Blocks
import ArtinConjecture.SolubleLayers.TwistPolynomials.Gauge
import ArtinConjecture.SolubleLayers.TwistPolynomials.SkewPairs
import ArtinConjecture.SolubleLayers.TwistPolynomials.FieldOfValues
namespace ArtinSoluble.G.Can.Exp
open Matrix Charts
variable {p d : ℕ} [Fact p.Prime] {Λ : R.SliceRing p d} (V : Values Λ) {ι Δ : Type} [Fintype ι] [DecidableEq ι]
  [CommGroup Δ] [Fintype Δ] [DecidableEq Δ] (ω : Δ →* V.Oˣ) (σ : Δ)

structure Artin (a : (Δ →* V.Oˣ) → Finset ι → V.O) (A : Finset (ι × Δ) → V.O) : Prop where
  ω_σ : ω σ = -1
  σ_sq : σ * σ = 1
  gen : ∀ g, ω g = 1 ∨ ω (g * σ) = 1
  red_char : ∀ (x : Δ →* V.Oˣ) g, ω g = 1 → V.red (x g) = 1
  one : ∀ x, a x ∅ = 1
  conn : ∀ x, Connected (V.red ∘ a x)
  red_eq : ∀ x y, V.red ∘ a x = V.red ∘ a y ↔ x σ = y σ
  inj : ∀ x y, x σ = 1 → y σ = 1 → a x = a y → x = y
  artin : ∀ (Δ' : Type) [CommGroup Δ'] [Fintype Δ'] [DecidableEq Δ'] (f : Δ →* Δ'), Function.Surjective f →
    f.ker ≤ ω.ker → ∃ b : (Δ →* V.Oˣ) → Finset (ι × Δ') → V.Ω, (∀ x, b x ∅ = 1) ∧
      (∀ t, ev (V.inc ∘ A) (t ∘ Prod.map id f) = 0 ↔ ∃ x, ev (b x) t = 0) ∧
      ∀ x t, ev (b x) (t ∘ Prod.fst) = 0 ↔ ∃ y : Δ →* V.Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (V.inc ∘ a y) t = 0

structure Sol (a : Finset ι → V.O) (A : Finset (ι × Δ) → V.O) (G : Matrix (ι × Δ) (ι × Δ) V.Ω) : Prop where
  inv : Inv G
  poly : pminor G = V.inc ∘ A
  base : pminor (blk G (1 : Δ →* V.Oˣ)) = V.inc ∘ a
  alt : ∀ i j, blk G (1 : Δ →* V.Oˣ) j i = -blk G (1 : Δ →* V.Oˣ) i j

variable {V ω σ}
section
variable {a : (Δ →* V.Oˣ) → Finset ι → V.O} {A : Finset (ι × Δ) → V.O} {G : Matrix (ι × Δ) (ι × Δ) V.Ω}
  (h : Artin V ω σ a A) (s : Sol V (a 1) A G) {x y η : Δ →* V.Oˣ}
include h

include s

theorem Artin.integral : ∃ G₀ : Matrix (ι × Δ) (ι × Δ) V.O, G₀.map V.inc = G := by
  have : ∀ i j, ∃ z, V.inc z = blk G (1 : Δ →* V.Oˣ) i j := fun i j => by
    rcases eq_or_ne i j with rfl | e
    · exact ⟨_, (congrFun s.base {i}).symm.trans (principalMinor_singleton _ _)⟩
    · refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow two_pos ?_
      suffices e : blk G (1 : Δ →* V.Oˣ) i j ^ 2 = V.inc (br (a 1) i j) by rw [e]; exact isIntegral_algebraMap
      have := bracket_principalMinor (blk G (1 : Δ →* V.Oˣ)) e
      rw [s.base, s.alt i j] at this
      simpa [br, sq] using this.symm
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι V.O, g.map V.inc = blk G (1 : Δ →* V.Oˣ) := by
    choose g hg using this
    exact ⟨g, funext₂ hg⟩
  have h1 : pminor (g.map V.red) = V.red ∘ a 1 := funext fun J => by
    rw [principalMinor_map₂]; exact congrArg _ (V.inc_injective (by rw [← principalMinor_map₂, hg, s.base]; rfl))
  choose G₀ hG using integral_of_pushes (G := G) (g := g) Prod.fst_surjective (fun J => ⟨_, (congrFun s.poly J).symm⟩)
    s.inv.perm (fun k q => by
      rw [hg, Finset.sum_filter, Fintype.sum_prod_type_right]
      exact (Fintype.sum_equiv (.mulLeft k.2) _ _ fun d => by rw [← s.inv _ _ k.2]; simp).symm)
    fun X h2 h3 => by
      simpa [← V.isUnit_iff] using (h1 ▸ h.conn 1 : Connected (pminor (g.map V.red))).irred X h2 h3
  exact ⟨G₀, funext₂ hG⟩

variable [Nontrivial ι] [Roots V.O]
attribute [local instance] finite_dual

end

end ArtinSoluble.G.Can.Exp
