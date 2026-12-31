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
def kp (l : ℕ) [Fact l.Prime] (ζ : ℕ → Qb) (g : G) (y y' : ℕ → Qb) : ℤ_[l] :=
  Classical.epsilon fun κ => ∀ n, g (y n) = zn ζ n κ * y' n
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
section
open scoped Matrix Pointwise Classical Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField PadicInt Filter
open EllipticTateModule (IsOpenKernelHom IsValuationRingOf ez zO)
open TotallyRealModularity.P.H (zp)
noncomputable section
namespace TotallyRealModularity.H.r
variable {l : ℕ} [hl : Fact l.Prime] {ζ : ℕ → Qb}
def eu (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ := Units.map (zO l).toMonoidHom (ez l g)
lemma coe_cyclotomicUnit (g : G) : (eu l g : Ol l) = eo l g := rfl
def sg (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) : Rep 2 (Ol l) := fun g => Matrix.GeneralLinearGroup.mk''
  !![μ g, μ g * c g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ); 0, μ g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ)] (by
    rw [Matrix.det_fin_two_of, mul_zero, sub_zero]; exact (μ g * (μ g * (eu l g * ψ g)⁻¹)).isUnit)
lemma val_triangularRep (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) (g : G) : (sg μ ψ c g).val =
  !![(μ g : Ol l), μ g * c g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ); 0, μ g * ((eu l g * ψ g)⁻¹ : (Ol l)ˣ)] := rfl
lemma uinv (u : (Ol l)ˣ) : (((u⁻¹ : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg (fun x : Ol l => (x : Ql l)) u.inv_mul)
lemma val_generic_triangularRep (μ ψ : G → (Ol l)ˣ) (c : G → Ol l) (g : G) : (gen (sg μ ψ c) g).val =
    !![((μ g : Ol l) : Ql l), (μ g : Ol l) * c g * (eps l g * (ψ g : Ol l))⁻¹; 0, (μ g : Ol l) * (eps l g * (ψ g : Ol l))⁻¹] := by
  have : (((eu l g * ψ g)⁻¹ : (Ol l)ˣ) : Ol l) = (eps l g * (ψ g : Ol l))⁻¹ := uinv _
  rw [← this]
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma lift_GL (W : GL (Fin 2) (kl l)) : ∃ X : GL (Fin 2) (Ol l), Matrix.GeneralLinearGroup.map (residue _) X = W := by
  choose m hm using fun i j => residue_surjective (W.val i j)
  have e : (residue (Ol l)).mapMatrix (Matrix.of m) = W.val := by ext i j; exact hm i j
  refine ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.of m) ((residue_ne_zero_iff_isUnit _).1 ?_), Units.ext e⟩
  rw [RingHom.map_det, e]; exact (Matrix.isUnit_iff_isUnit_det _).1 W.isUnit |>.ne_zero
end TotallyRealModularity.H.r
end
end
