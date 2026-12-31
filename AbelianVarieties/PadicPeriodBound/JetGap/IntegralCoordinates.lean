import AbelianVarieties.PadicPeriodBound.JetGap.Ground

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem
namespace Lq

variable {L G : Type} [Field L] [NumberField L] {n : ℕ} (r : Res L n)
def ez (G : Type) : (G × B L → ℤ) →+ (G → r.O) where
  toFun z g := ∑ b, (z (g, b) : r.O) * r.ρ (RingOfIntegers.basis L b)
  map_zero' := funext fun g => by simp
  map_add' z z' := funext fun g => by simp [add_mul, Finset.sum_add_distrib]
theorem integralCoordMap_apply (z : G × B L → ℤ) (g) : ez r G z g = ∑ b, (z (g, b) : r.O) * r.ρ (RingOfIntegers.basis L b) := rfl
theorem integralCoordMap_eq_equivFun_symm (z : G × B L → ℤ) (g) : ez r G z g = r.ρ ((RingOfIntegers.basis L).equivFun.symm fun b => z (g, b)) := by
  simp [integralCoordMap_apply]
theorem integralCoordinates_surjective : Function.Surjective (ez r G) := fun v => by
  choose a ha using fun g => r.surj (v g)
  refine ⟨fun p => (RingOfIntegers.basis L).equivFun (a p.1) p.2, funext fun g => ?_⟩
  exact (integralCoordMap_eq_equivFun_symm r _ g).trans ((congrArg r.ρ ((RingOfIntegers.basis L).equivFun.symm_apply_apply (a g))).trans (ha g))
theorem integralCoordMap_eq_zero_iff {z : G × B L → ℤ} : ez r G z = 0 ↔ ∀ p, (n : ℤ) ∣ z p := by
  constructor
  · rintro h ⟨g, b⟩
    obtain ⟨c, e⟩ := (r.ker _).1 ((integralCoordMap_eq_equivFun_symm r z g).symm.trans (congrFun h g))
    have := congrFun (congrArg (RingOfIntegers.basis L).equivFun e) b
    rw [LinearEquiv.apply_symm_apply, ← nsmul_eq_mul, map_nsmul, Pi.smul_apply, nsmul_eq_mul] at this
    exact ⟨_, this⟩
  · intro h
    have z0 : (n : r.O) = 0 := by rw [← map_natCast r.ρ]; exact (r.ker _).2 dvd_rfl
    refine funext fun g => Finset.sum_eq_zero fun b _ => ?_
    obtain ⟨c, e⟩ := h (g, b)
    simp [e, z0]
theorem exists_E (G : Type) : ∃ E : (G × B L → ZMod n) ≃+ (G → r.O), ∀ z : G × B L → ℤ, E (fun p => z p) = ez r G z := by
  have k : ∀ z z' : G × B L → ℤ, ez r G z = ez r G z' ↔ ∀ p, (z p : ZMod n) = z' p := fun z z' => by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, integralCoordMap_eq_zero_iff]
    exact forall_congr' fun p => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).symm
  let F : (G × B L → ZMod n) →+ (G → r.O) := AddMonoidHom.mk' (fun y => ez r G fun p => (y p).cast) fun y y' => by
    rw [← map_add, k]; simp
  have hF : ∀ z : G × B L → ℤ, F (fun p => z p) = ez r G z := fun z => (k (fun p => (z p : ZMod n).cast) z).2 fun p => by simp
  refine ⟨AddEquiv.ofBijective F ⟨fun y y' e => funext fun p => by simpa using (k (fun p => (y p).cast) fun p => (y' p).cast).1 e p, fun v => ?_⟩, hF⟩
  obtain ⟨z, rfl⟩ := integralCoordinates_surjective r v
  exact ⟨_, hF z⟩
theorem card_V [Fintype G] : Nat.card (G → r.O) = n ^ card (G × B L) := by
  obtain ⟨E, -⟩ := exists_E r G
  rw [← Nat.card_congr E.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
theorem one_lt [Fintype G] [Nonempty G] (h : 1 < n) : 1 < Nat.card (G → r.O) := by
  rw [card_V]; exact Nat.one_lt_pow card_ne_zero h

variable [Fintype G] [DecidableEq G] {r} {f f' : En G r.O} {t t' : Matrix (G × B L) (G × B L) ℤ}
def zM {G' : Type} (θ : Matrix G' G (𝓞 L)) : Matrix (G' × B L) (G × B L) ℤ :=
  fun p q => (RingOfIntegers.basis L).repr (θ p.1 q.1 * RingOfIntegers.basis L q.2) p.2
omit [Fintype G] [DecidableEq G] in
theorem cast_integralMatrix_eq_rationalMatrix {G' : Type} (θ : Matrix G' G (𝓞 L)) : intCastMatrix₂ ℚ (zM θ) = ratM (θ.map (algebraMap _ L)) := by
  ext p q
  rw [ratM, map_apply, integralBasis_apply, ← map_mul, integralBasis_repr_apply]; rfl
open Classical in
def pj (O : Type) [CommRing O] (P : G → Prop) : En G O := lin (diagonal fun a => if P a then 1 else 0)
variable {A : Arith} {q : Nat.Primes} {d : ℕ} [Nonempty G] {dc : DecidableEq (G × B L)} (w : Wn A q d (G × B L))
  {r : Res L (q.1 ^ d)} {f f' : En G r.O}
end Lq

end PeriodBoundJetGap
