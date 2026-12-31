import ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
import ArtinConjecture.SolubleLayers.ZetaCocycles.Identities
import ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import ArtinConjecture.SolubleLayers.PadicPeriods.Weights

noncomputable section

namespace ArtinSoluble.Z

open Filter Topology Ultra
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L₁ : LimitField p} {F : Flip B} {𝒞 : Coeffs B} {S T : Set (Place p)}
  {k : GQ → Finset ℤ} {τ : GQ} {χ : Twist L}

theorem exists_of_fixed (h : IsFixedField L.toSubgroup) : ∃ M : OpenSubgroup GQ, ∀ g, toAbsoluteGalois p g ∈ M ↔ g ∈ L := by
  have q : IsQuotientMap (toAbsoluteGalois p) := .of_surjective_continuous toAbsGaloisRat_surjective (toAbsoluteGalois p).continuous
  have mem : ∀ g, ofAbsGaloisRat p (toAbsoluteGalois p g) ∈ L.toSubgroup ↔ g ∈ L.toSubgroup := fun g => by
    simpa using L.toSubgroup.mul_mem_cancel_right (h (g⁻¹ * ofAbsGaloisRat p (toAbsoluteGalois p g)) (by simp)) (y := g)
  exact ⟨⟨L.toSubgroup.comap (ofAbsGaloisRat p), q.isOpen_preimage.1 (by convert L.isOpen; exact Set.ext mem)⟩, mem⟩

theorem IsFieldSeq.of_fixed {G : ℕ → Subgroup GQ} (hG : IsFieldSeq L.toSubgroup G) (h : IsFixedField L.toSubgroup) :
    ∀ᶠ m in NatHyperfilter, ∀ g, toAbsoluteGalois p g ∈ G m ↔ g ∈ L := by
  obtain ⟨M, e⟩ := exists_of_fixed h
  have : IsFieldSeq L.toSubgroup fun _ => M.toSubgroup := fun s => (e _).symm.trans (toGQ_ofSeq_mem_iff_eventually M s)
  exact (hG.unique this).mono fun m k => k ▸ e

theorem Flip.MemTwistComponent.mono (h : F.MemTwistComponent k τ S χ) (le : S ⊆ T) : F.MemTwistComponent k τ T χ := h.imp fun _ h => { h with unr := h.unr.mono le }

def OnCl (S : Set (Place p)) (f : L.toSubgroup → Qp p) : Prop := ∃ g, Continuous g ∧ f = g ∘ toCl _ S

theorem OnCl.of {f : L.toSubgroup → Qp p} (c : Continuous f) (h : ∀ a b, toCl _ S a = toCl _ S b → f a = f b) : OnCl S f := by
  obtain ⟨g, e⟩ := (Function.factorsThrough_iff f).1 fun a b => h a b
  exact ⟨g, (IsQuotientMap.of_surjective_continuous (toCl_surjective _ S) (toCl _ S).continuous).continuous_iff.2 (e ▸ c), e⟩

variable {A A₁ J : Type} [CommRing A] [CommRing A₁] {X : Family B L A} {X₁ : Family B L₁ A₁} {f : L.toSubgroup → Qp p}

theorem Family.OnOpen.isConj {j : A₁ →+* A} (h : X.OnOpen X₁ j Form.IsBC) (hL : IsFixedField L.toSubgroup)
    (hL₁ : IsFixedField L₁.toSubgroup) {a : 𝔾 p} (ha : a ∈ L) (n : ∀ g, a * g * a⁻¹ ∈ L₁ ↔ g ∈ L₁) :
    X.OnOpen X₁ j fun _ π => π.IsConj (toAbsoluteGalois p a) π := h.imp fun d h => ⟨h.1, fun x hx ne => by
  obtain ⟨m, b⟩ := h.2 x hx ne
  refine ⟨m, ?_⟩
  filter_upwards [b, (X.field x hx).of_fixed hL, (X₁.field _ m).of_fixed hL₁] with _ b e e₁
  exact b.isConj ((e a).2 ha) ((toAbsGaloisRat_surjective (p := p)).forall.2 fun g => by rw [← map_inv, ← map_mul, ← map_mul, e₁, e₁, n])⟩

section
variable [NormedAddCommGroup J] [NormedSpace 𝒞.C J] {y : A → J} (hy : X.IsLin 𝒞 y) (Θ : Flipped X 𝒞 F k)

abbrev Coeffs.nontriv (𝒞 : Coeffs B) : NontriviallyNormedField 𝒞.C where
  toNormedField := 𝒞.field
  non_trivial := (NormedField.exists_one_lt_norm (Qp p)).elim fun c h => ⟨algebraMap _ _ c, by rwa [norm_algebraMap']⟩

include hy

theorem Family.IsLin.continuous (l : J →ₗ[𝒞.C] 𝒞.C) : Continuous l :=
  letI := 𝒞.nontriv; haveI := 𝒞.bd.complete; haveI := hy.finite; l.continuous_of_finiteDimensional

theorem Family.IsLin.comp (l : J →ₗ[𝒞.C] 𝒞.C) : X.IsLin 𝒞 fun a => l (y a) := by
  refine ⟨inferInstance, by simp [hy.add], fun a b c h => by simp [hy.smul a b c h], fun r hr => ?_⟩
  obtain ⟨d, hd, h⟩ := (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall).1 ((hy.continuous l).tendsto 0) r hr
  exact (hy.cont d hd).imp fun n k a ha => by simpa using h (y a) (by simpa using k a ha)

theorem Family.IsLin.mul (b : A) : X.IsLin 𝒞 fun a => y (b * a) :=
  ⟨hy.finite, by simp [mul_add, hy.add], fun a d c h => by rw [mul_left_comm, hy.smul _ d c h],
    fun r hr => (hy.cont r hr).imp fun _ h _ ha => h _ (Ideal.mul_mem_left _ b ha)⟩

variable (hS : IsLevel L S) (h0 : X.S₀ ⊆ S) (hχ : F.MemTwistComponent k τ S χ) (hf : OnCl (S \ F.mix) f)
include hS h0 hχ hf

end

end ArtinSoluble.Z
