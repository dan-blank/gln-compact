import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.Steps.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Vertices.NonvanishingPairing
import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.ClassStabilizer

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open Multiplicative AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups MulAut
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (pr : ProP p F) {D : Subgroup F} (c : IsClosed (D : Set F))
include pr
theorem as_ex (φ : F →* F) (h : Continuous φ) {y z : F} {u : ℤ_[p]} (e : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p y u (φ y)) (m : z ∈ Cyc y) : AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p z u (φ z) := by
  obtain ⟨a, m⟩ := exists_padicPower_of_mem_cyc pr m
  obtain ⟨w, q⟩ := exists_padicPower pr z u
  exact padicPower_unique (padicPower_trans m q) (mul_comm u a ▸ padicPower_trans e (padicPower_map φ h m)) ▸ q
include c
omit pr c
theorem as_all {P : ℤ_[p] → Prop} (c : IsClosed {z | P z}) (h0 : P 0) (h : ∀ z, P z → P (z + 1)) (z) : P z := PadicInt.denseRange_natCast.induction_on z c fun n => n.rec (by simpa) fun n i => by simpa using h _ i
omit hp
theorem powersKeepFlags_holds : PowersKeepFlags := by
  intro p _ F _ _ _ _ _ _ k n g G x _ pr _ _ s u I c ⟨f, a, b⟩
  suffices ∀ m : ℕ, ∃ J : G.Iso G, J.τ = (I.τ ^ m : Equiv.Perm _) ∧ G.NatBy p G (s ^ m : MulAut F) (u ^ m : ℤ_[p]ˣ) J from ⟨Nat.card (Equiv.Perm (AbsoluteGrothendieck.MarkedGraphOfGroups.GraphFlag k n)), Nat.card_pos.ne', fun j => (this _).imp fun J h => ⟨h.1.trans (by
    rw [pow_mul, pow_card_eq_one', one_pow]; rfl), h.2⟩⟩
  refine fun m => m.rec ⟨⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl⟩, rfl, 1, by simp, fun b => ⟨1, one_mem _, by simpa using (exists_padicPower pr (G.y b) 1).elim fun _ => padicPower_one_self⟩⟩ fun m ⟨J, e, f', a', b'⟩ =>
    ⟨⟨J.σ.trans I.σ, J.τ.trans I.τ, fun b => (I.hvx _).trans (congrArg _ (J.hvx b)), fun b => (congrArg _ (J.hfl b)).trans (I.hfl _)⟩, by rw [pow_succ', ← e]; rfl, fun v => s (f' v) * f (J.σ v),
      fun v d => (a' v d).trans ((a ..).trans (by simp [pow_succ', mul_assoc])), fun z => ?_⟩
  obtain ⟨d', m', w'⟩ := b' z
  obtain ⟨d, m, w⟩ := b (J.τ z)
  rw [J.hvx] at m w
  exact ⟨_, mul_mem ((a ..).1 m') m, by
    have := padicPower_conj (f (J.σ (G.vx z)) * d)⁻¹ (padicPower_map s.toMonoidHom c w')
    rw [inv_inv] at this
    simpa [pow_succ', mul_assoc] using padicPower_trans w this⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
