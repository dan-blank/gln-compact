import Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.PotentiallyCrystallineLift
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.UnitResidues
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialFamily
import Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ y y' y'' : ℕ → Qb}
def zn (ζ : ℕ → Qb) (n : ℕ) (κ : ℤ_[l]) : Qb := ζ n ^ (toZModPow n κ).val
lemma padicCyclotomic_mul (g h : G) : ez l (g * h) = ez l g * ez l h := map_mul (cyclotomicCharacter Qb l) g.toRingEquiv h.toRingEquiv
def Sys (l : ℕ) (y : ℕ → Qb) : Prop := y 0 ≠ 0 ∧ ∀ n, y (n + 1) ^ l = y n
lemma Sys.ne (s : Sys l y) (n : ℕ) : y n ≠ 0 := by
  induction n with
  | zero => exact s.1
  | succ n ih => exact fun e => ih (by rw [← s.2, e, zero_pow hl.out.ne_zero])
def EventuallyNearOne (D : Subgroup G) (p : G → Prop) : Prop := ∀ᶠ g in 𝓝 (1 : G), g ∈ D → p g
lemma nr_iff {D : Subgroup G} {p : G → Prop} :
    EventuallyNearOne D p ↔ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D ⊓ Gal N, p g :=
  (krullTopology_mem_nhds_one_iff ℚ Qb _).trans (exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h _ a => h a.2 a.1, fun h g a b => h g ⟨b, a⟩⟩)
lemma EventuallyNearOne.and {D : Subgroup G} {p q : G → Prop} (a : EventuallyNearOne D p) (b : EventuallyNearOne D q) : EventuallyNearOne D fun g => p g ∧ q g :=
  (Eventually.and a b).mono fun _ h m => ⟨h.1 m, h.2 m⟩
lemma EventuallyNearOne.mono {D : Subgroup G} {p q : G → Prop} (a : EventuallyNearOne D p) (b : ∀ g ∈ D, p g → q g) : EventuallyNearOne D q :=
  Eventually.mono a fun g h m => b g m (h m)
lemma residue_padicInt (a : ℤ_[l]) : residue _ (zO l a) = ((toZMod a).val : kl l) := by
  have := toZMod_spec a
  rw [maximalIdeal_eq_span_p, Ideal.mem_span_singleton, ZMod.cast_eq_val] at this
  obtain ⟨d, e⟩ := this
  have l0 : residue (Ol l) l = 0 := LocalLiftingRing.res_eq_zero.2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1)
  conv_lhs => rw [sub_eq_iff_eq_add.1 e]
  simp only [map_add, map_mul, map_natCast] at l0 ⊢
  rw [l0, zero_mul, zero_add]
def eo (l : ℕ) [Fact l.Prime] (g : G) : Ol l := zO l (ez l g)
structure Good (ζ : ℕ → Qb) (D : Subgroup G) (P : Ideal Zb) (ψ : G → (Ol l)ˣ) (c : G → Ol l) : Prop where
  twistedCocycle₃ : ∀ g ∈ D, ∀ h ∈ D, c (g * h) = c g + eo l g * ψ g * c h
  cont : ∀ n : ℕ, EventuallyNearOne D fun g => (l : Ol l) ^ n ∣ c g
  kum : ∃ (I : Type) (_ : Fintype I) (y : I → ℕ → Qb) (κ : I → G → ℤ_[l]) (a : I → Ol l),
    (∀ i, Sys l (y i) ∧ ∀ O, IsValuationRingOf O P → O.valuation (y i 0) = 1) ∧
    EventuallyNearOne D fun g => (∀ i n, g (y i n) = zn ζ n (κ i g) * y i n) ∧ c g = ∑ i, a i * zO l (κ i g)
variable {D : Subgroup G} {D' : Subgroup D}
def ot (t : D ⧸ D') : G := (t.out : D)
lemma cosetRep_mem (t : D ⧸ D') : ot t ∈ D := t.out.2
def ac (g : G) (t : D ⧸ D') : D ⧸ D' := if h : g ∈ D then (⟨g, h⟩ : D) • t else t
end TotallyRealModularity.H.r
end
end
