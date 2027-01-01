import ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Rings
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems

noncomputable section
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {G H A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]
  [IsAdicComplete (maximalIdeal A) A] {E : Edge p G} {E' : Edge p H} {Θ F : E.𝔸 A}

local instance (priority := low) padicAlg : NormedAlgebra ℚ_[p] (Ultra ℂ_[p]) := .restrictScalars ℚ_[p] ℂ_[p] _

abbrev up : Chars G ℂ_[p] →* Chars G (Ultra ℂ_[p]) := Chars.map (algebraMap _ _) Ultra.norm_const

variable (E) in
def Ratio (Θ F : Chars G ℂ_[p] → Ultra ℂ_[p]) (Q : Polynomial (Ultra ℂ_[p])) (g : G) (z : Roots p ℂ_[p]) (δ : Chars G ℂ_[p]) : Prop :=
  ∀ ξ, IsOfFinOrder ξ → ∃ᶠ χ in atTop.map (E.θ z · * (δ * ξ)), Θ χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * F χ

variable {Q : Polynomial (Ultra ℂ_[p])} {g : G} {z : Roots p ℂ_[p]} {δ : Chars G ℂ_[p]}

theorem Ratio.mp {Θ F} (h : Ratio E Θ F Q g z δ) (P : Chars G ℂ_[p] → Prop)
    (k : ∀ᶠ χ in E.near ℂ_[p], Θ χ = Q.eval (algebraMap ℂ_[p] _ (χ g)) * F χ → P χ) (ξ) (f : IsOfFinOrder ξ) :
    ∃ᶠ n in atTop, P (E.θ z n * (δ * ξ)) := frequently_map.1 ((h ξ f).mp (k.filter_mono (E.tendsto_θ_mul z _)))

variable (p) in
theorem pow_sub_mem {d : A} (h : d - 1 ∈ maximalIdeal A) (n) : d ^ p ^ n - 1 ∈ maximalIdeal A ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_mul, ← mul_geom_sum]
    exact Ideal.mul_mem_mul ih (Ideal.Quotient.eq_zero_iff_mem.1 (by
      simpa [Ideal.Quotient.eq.2 h] using Ideal.Quotient.eq_zero_iff_mem.2 (PComplete.mem_maximalIdeal p A)))

variable (p) in
theorem exists_power {d : A} (h : d - 1 ∈ maximalIdeal A) : ∃ f : AddChar ℤ_[p] A, f 1 = d ∧ ∀ a, f a - 1 ∈ maximalIdeal A := by
  have pw := pow_sub_mem p h
  have cg : ∀ {n} {a b : ℕ}, (a : ZMod (p ^ n)) = b → Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) (d ^ a) = Ideal.Quotient.mk _ (d ^ b) :=
    fun {n a b} e => by
      rw [map_pow, map_pow]
      exact pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff ..).1 e) (Ideal.Quotient.eq.2 (by simpa using pw n))
  have : ∀ a : ℤ_[p], ∃ f, ∀ n, Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) (d ^ (a.toZModPow n).val) = Ideal.Quotient.mk _ f :=
    fun a => IsPrecomplete.prec' _ fun le => cg (by simp [PadicInt.cast_toZModPow _ _ le])
  choose f e using this
  have ext : ∀ {a b : A}, (∀ n, Ideal.Quotient.mk (maximalIdeal A ^ n • ⊤) a = Ideal.Quotient.mk _ b) → a = b := IsHausdorff.eq_iff_smodEq.2
  have nat : ∀ m : ℕ, f m = d ^ m := fun m => ext fun n => (e _ n).symm.trans (cg (by simp))
  refine ⟨⟨f, by simpa using nat 0, fun a b => ext fun n => ?_⟩, by simpa using nat 1, fun a => ?_⟩
  · rw [map_mul, ← e, ← e, ← e, ← map_mul, ← pow_add]; exact cg (by simp)
  · have : d ^ (a.toZModPow 1).val - f a ∈ maximalIdeal A := by simpa using Ideal.Quotient.eq.1 (e a 1)
    exact Ideal.Quotient.eq.1 ((Ideal.Quotient.eq.2 this).symm.trans (by simp [Ideal.Quotient.eq.2 h]))

end ArtinSoluble.L.Fam.NormRelations
