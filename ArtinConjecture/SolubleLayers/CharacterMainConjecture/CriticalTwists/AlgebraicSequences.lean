import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Sequences
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderSequences
import ArtinConjecture.SolubleLayers.ZetaCocycles.FlippedFunctions
noncomputable section
namespace ArtinSoluble.C.Mix.AlgebraicSequences₂
open Z Filter Topology Ultra
open PadicHodge (Qp)
open P (toPadicComplex₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K L : LimitField p} {S T : Set (Place p)} {χ ψ : Twist L}
  {X Y : ℕ → GQ → ℂ_[p]} {k l : GQ → ℤ} {S' T' : ℕ → Set QPlace}

theorem mono (h : IsAlgSeq B S χ k S' X) (t : IsSetSeq T T') (le : S ⊆ T) : IsAlgSeq B T χ k T' X :=
  ⟨t, h.lim, (h.alg.and (h.level.subset t le)).mono fun _ ⟨⟨c, a⟩, s⟩ => ⟨{ c with unr := fun v n => c.unr v (mt (@s v) n) }, a⟩, h.const⟩

theorem mul (h : IsAlgSeq B S χ k S' X) (h' : IsAlgSeq B S ψ l T' Y) : IsAlgSeq B S (χ * ψ) (k + l) S' fun m => X m * Y m := by
  obtain ⟨a, a0, x, hx⟩ := h.const
  obtain ⟨b, b0, y, hy⟩ := h'.const
  refine ⟨h.level, fun s m => (congrArg _ (map_mul emb _ _)).mpr ((h.lim s m).mul (h'.lim s m)), ?_, a * b, mul_pos a0 b0, x ^ b * y ^ a,
    (hx.and hy).mono fun m e g k => by simp only [Pi.mul_apply, Pi.pow_apply, ← e.1 g k, ← e.2 g k]; ring⟩
  filter_upwards [h.alg, (mono h' h.level le_rfl).alg] with m ⟨c, a⟩ ⟨d, b⟩
  exact ⟨{ cont := c.cont.mul d.cont, one := by simp [c.one, d.one], unr := fun v n i x y => by simp [c.unr v n i x y, d.unr v n i x y],
           mul := fun a x b y => by simp only [Pi.mul_apply, c.mul a x b y, d.mul a x b y]; ring }, a.mul b⟩

variable (fixed : IsFixedField L.toSubgroup)
include fixed

theorem of_fixed {α} (a : IsAlg B (fixedGrp L) α k) (t : IsSetSeq T T') (c : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp L) (T' m) α) :
    ∃ ψ : Twist L, (∀ g, toPadicComplex₂ (ψ g).1 = α (toAbsoluteGalois p g)) ∧ IsAlgSeq B T ψ k T' fun _ => α := by
  obtain ⟨μ, e, -⟩ := a.wt
  obtain ⟨f, cf, ef⟩ := AtZero.exists_hom fixed (AtZero.isChar a)
  replace e : ∀ g : L.toSubgroup, toPadicComplex₂ (μ (toAbsoluteGalois p g)).1 = f g := fun g => (e _ (AtZero.mem_fixed fixed g)).trans (ef g).symm
  obtain ⟨η, k⟩ : ∃ η : Twist L, ∀ g, η g = μ (toAbsoluteGalois p g) :=
    let η : L.toSubgroup →* (Qp p)ˣ := .mk' (fun g => μ (toAbsoluteGalois p g)) fun x y => Units.ext (toPadicComplex₂.injective (by rw [Units.val_mul, toPadicComplex₂.map_mul, e, e, e, map_mul]))
    ⟨⟨η, Continuous.of_coeHom_comp (f := η) (AtZero.iso.comp_continuous_iff.1 (cf.congr fun g => (e g).symm))⟩, fun _ => rfl⟩
  simp only [← k, ef] at e
  refine ⟨η, e, t, fun s i => ?_, c.mono fun _ c => ⟨c, a⟩, 1, one_pos, α, .of_forall (by simp)⟩
  change HasLim _ (algebraMap ℂ_[p] _ (toPadicComplex₂ (η ⟨_, i⟩).1))
  rw [e]
  simpa using (hasLim_zero_iff.2 (tendsto_sub_nhds_zero_iff.2 (AtZero.lim_seq fixed (AtZero.isChar a) i))).add (.const (α (toAbsoluteGalois p (ofSeq p s))))

end ArtinSoluble.C.Mix.AlgebraicSequences₂
