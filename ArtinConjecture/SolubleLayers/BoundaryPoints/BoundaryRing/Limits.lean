import ArtinConjecture.SolubleLayers.BoundaryPoints.Hypotheses
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Twisting
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Evaluation
import ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Valuation
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.BanachRingSums

noncomputable section
namespace ArtinSoluble.D
open Filter Topology IsLocalRing BoundaryPointRing
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer}
  {C : Type} [NormedField C] [NormedAlgebra (Qp p) C] {Z : Zeta Y C} {𝒯 : Torus Y L} {η : L.G →* (Qp p)ˣ}

namespace BoundaryPointRing

instance : IsInt p Y.O := ⟨Y.O_injective, Y.O_range⟩

instance : Nonempty (Y.𝕋 →ₐ[Y.O] Y.O) := ⟨Y.origin, fun a => by simp [ArtinSoluble.R.Family.origin, Y.axis_O]⟩

instance isPrime_𝔓 : Y.𝔓.IsPrime := RingHom.ker_isPrime _

theorem norm_twist (ξ) (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p)‖ = 1 := by
  have := P.Disc.norm_add_of_lt (a := 1) ((𝒯.norm_twist ξ h g).trans_eq norm_one.symm)
  rwa [add_sub_cancel, norm_one] at this

instance : NeZero D.f := ⟨by have := D.three_le; omega⟩

instance : CharP (Y.𝕋 ⧸ Y.𝔓) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
  rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, ArtinSoluble.R.Family.𝔓, RingHom.mem_ker, map_natCast,
    ← map_natCast (algebraMap (ResidueField Y.O) _), CharP.cast_eq_zero, map_zero])

end BoundaryPointRing

namespace Zeta
variable (Z 𝒯) (s : Seq Y)

variable {Z 𝒯 s} {f : 𝒯.Λ →+* Val p C}

theorem IsBd.of (h : Z.IsBd 𝒯 s f) (a) : (f (Iwasawa.of _ a) : Lim C) = Lim.of C fun t => (Z.crit 𝒯 t a).1 :=
  let ⟨_, h, e⟩ := h; (e _).trans (congrArg _ (funext fun t => (h t).ξ a))

theorem IsBd.eq (h : Z.IsBd 𝒯 s f) : f.comp (algebraMap _ _) = s.val C ∧ 𝒯.U f = Z.U 𝒯 s 1 := by
  have e : f.comp (algebraMap _ _) = s.val C := let ⟨_, h, e⟩ := h
    RingHom.ext fun a => Subtype.ext ((e _).trans (congrArg (Lim.of C) (funext fun t => RingHom.congr_fun (h t).x a)))
  refine ⟨e, congrArg₂ (fun a b => (Y.rep L a).twist b) e (MonoidHom.ext fun g => Units.ext (Subtype.ext ?_))⟩
  have k (a : ℤ_[p]) : (f (algebraMap _ _ a) : Lim C) = Lim.of C fun _ => zq a :=
    (congrArg Subtype.val (RingHom.congr_fun e (algebraMap _ _ a))).trans (congrArg (Lim.of C) (funext fun t => pt_padic (s.x t.1) _ a))
  refine (congrArg₂ (· * ·) (k _) (h.of (𝒯.π g))).trans ?_
  rw [coe_valChar C fun _ _ => (norm_twist _ L.isReal_one _).le, ← map_mul]
  simp only [mul_one]; rfl

variable (Z 𝒯 s)

end Zeta
end ArtinSoluble.D
