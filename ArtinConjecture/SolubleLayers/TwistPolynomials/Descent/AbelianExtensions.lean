import ArtinConjecture.SolubleLayers.TwistPolynomials.ArtinFormalism
import ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Torus
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
noncomputable section
namespace ArtinSoluble.G.Descent
open R Charts
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' ι'' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {u v x : Place p} {S W Z F : Set (Place p)} {g : 𝔾 p}
open PlaceDescent
variable [Fintype ι] [DecidableEq ι] {Δ : Type} [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]

structure Quo (L L' : LimitField p) (Δ : Type) [CommGroup Δ] where
  γ : L.toSubgroup →* Δ
  s : Δ → L.toSubgroup
  le : L' ≤ L
  ker : ∀ g, γ g = 1 ↔ (g : 𝔾 p) ∈ L'
  sec : ∀ d, γ (s d) = d
  pGroup : IsPGroup p Δ

namespace Quo
variable (Q : Quo L L' Δ)

include Q in
theorem card : L'.toSubgroup.relIndex L = Fintype.card Δ := by
  rw [Subgroup.relIndex, show L'.toSubgroup.subgroupOf L = Q.γ.ker from Subgroup.ext fun g => (Q.ker g).symm, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfRightInverse Q.γ Q.s Q.sec).toEquiv

include Q in
theorem galois : IsGaloisExt L.toSubgroup L' := ⟨Q.le, fun g hg x hx =>
  (Q.ker (⟨g, hg⟩ * ⟨x, Q.le hx⟩ * ⟨g, hg⟩⁻¹)).1 (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact (Q.ker _).2 hx)⟩

theorem smul_mem {a b : L.toSubgroup} (h : Q.γ a = Q.γ b) (v : Place p) : (a : 𝔾 p) • v ∈ ((b : 𝔾 p) • v).prime L' :=
  ⟨_, (Q.ker (a * b⁻¹)).1 (by simp [h]), by simp [mul_smul]⟩

def places (w : ι → Place p) (a : ι × Δ) : Place p := (Q.s a.2 : 𝔾 p) • w a.1

theorem above (d : Distinct L w) (sp : ∀ i, (w i).Split L L') : Over L L' w (Q.places w) Prod.fst where
  lower := d
  upper := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain rfl := d i j (mem_prime_trans (mem_prime_symm (smul_mem_prime (Q.s b).2 _)) (mem_prime_trans (mem_prime_of_le Q.le h) (smul_mem_prime (Q.s a).2 _)))
    obtain ⟨x, hx, e⟩ := h
    lift x to L.toSubgroup using Q.le hx
    have := (Q.ker ((Q.s b)⁻¹ * x * Q.s a)).2 (sp i ⟨Place.mem_D.2 (by
      simpa only [places, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] using e), Subtype.property _⟩)
    simp only [map_mul, map_inv, Q.sec, (Q.ker x).2 hx, mul_one, inv_mul_eq_one] at this
    rw [this]
  mem a := smul_mem_prime (Q.s a.2).2 _
  surj := by rintro i _ ⟨g, hg, rfl⟩; exact ⟨(i, Q.γ ⟨g, hg⟩), Q.smul_mem (Q.sec _).symm _⟩

instance : Fintype (Δ →* C.Oˣ) := @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero (by
  rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]; exact Nat.card_pos.ne'))

end Quo

end ArtinSoluble.G.Descent
