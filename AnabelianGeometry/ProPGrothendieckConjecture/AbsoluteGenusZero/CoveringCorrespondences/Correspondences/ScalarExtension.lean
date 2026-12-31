import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.LinearFormOfValues

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {k : IntermediateField ℚ_[p] (Qb p)} {u y : F} {π : GaloisGroupOverLine k u →* padicAbsGaloisGroup p} {d : GaloisGroupOverLine k u} {m : ℕ}
  {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {ι : V →ₗ[ℚ_[p]] Ge (Qb p)⟮u, y⟯ → ℚ_[p]} {g : GaloisGroupOverLine k u →* End ℚ_[p] V} {H : Type} [AddCommGroup H] [Module ℂ_[p] H] {η : GaloisGroupOverLine k u →* End ℂ_[p] H}
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
theorem j1_in {C : IntermediateField (Qb p) F} {a : RingAut F} {l l' : Ge C → ℂ_[p]} (h : ∀ x y, l' (x * y) = l' x + l' y) (w : Ge C) (e : CarriesFunctionTo a l l') : CarriesFunctionTo ((liftTrivialOnConstants w).1.1 * a) l l' := fun x v o => by
  rw [← e x (w⁻¹ * v * w) fun z => w.1.symm_apply_eq.2 (o z)]
  refine add_left_cancel (a := l' w) ?_
  rw [← h w (_ * _), add_comm, ← h]
  congr 1
  group
end ProPGrothendieck.AbsoluteGenusZero.N
