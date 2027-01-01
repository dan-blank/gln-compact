import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

def homKernelSubgroup (W : Subgroup F) (φ : W → ℂ_[p]) (hφ : isContinuousHomToCp p W φ) : Subgroup F where
  carrier := {z | ∃ h : z ∈ W, φ ⟨z, h⟩ = 0}
  one_mem' := ⟨W.one_mem, CuspWeights.cpHom_map_one p hφ⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨W.mul_mem ha hb, ?_⟩
    have := hφ.2 ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha', hb', add_zero] at this
    exact this
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨W.inv_mem ha, ?_⟩
    have := CuspWeights.cpHom_map_inv p hφ ⟨a, ha⟩
    rw [ha', neg_zero] at this
    exact this

theorem isClosed_homKernelSubgroup (W : Subgroup F) (hW : IsClosed (W : Set F)) (φ : W → ℂ_[p])
    (hφ : isContinuousHomToCp p W φ) : IsClosed (homKernelSubgroup p W φ hφ : Set F) := by
  have h1 : IsClosed (φ ⁻¹' {0}) := isClosed_singleton.preimage hφ.1
  have h2 := hW.isClosedEmbedding_subtypeVal.isClosedMap _ h1
  convert h2 using 1
  ext z
  constructor
  · rintro ⟨h, h0⟩
    exact ⟨⟨z, h⟩, h0, rfl⟩
  · rintro ⟨w, h0, rfl⟩
    exact ⟨w.2, h0⟩

theorem isHom_eq_zero_of_mem_cyc (W : Subgroup F) (hW : IsClosed (W : Set F)) (φ : W → ℂ_[p])
    (hφ : isContinuousHomToCp p W φ) (w d : W) (hw : φ w = 0) (hd : (d : F) ∈ Cyc (w : F)) : φ d = 0 := by
  have hle : Cyc (w : F) ≤ homKernelSubgroup p W φ hφ :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨w.2, hw⟩)
      (isClosed_homKernelSubgroup p W hW φ hφ)
  obtain ⟨_, h0⟩ := hle hd
  exact h0

theorem sum_cusps_eq_zero_of_relator_eq_one {G : Type} [Group G] {g n : ℕ} (α β : Fin g → G) (y : Fin n → G)
    (hrel : rel α β y = 1) (φ : G → ℂ_[p]) (hφ : ∀ u v, φ (u * v) = φ u + φ v) :
    ∑ e, φ (y e) = 0 := by
  let ψ : G →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun z => Multiplicative.ofAdd (φ z))
    (fun u v => by rw [hφ, ofAdd_add])
  have h := congrArg ψ hrel
  rw [CuspWeights.map_rel₂, map_one, rel] at h
  have hc : ∀ i, ψ (α i) * ψ (β i) * (ψ (α i))⁻¹ * (ψ (β i))⁻¹ = 1 := fun i => by
    rw [mul_comm (ψ (α i)) (ψ (β i)), mul_inv_cancel_right, mul_inv_cancel]
  simp only [hc, List.prod_ofFn, Finset.prod_const_one, one_mul] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_prod, toAdd_one] at h2
  exact h2

variable {n : ℕ} {x : Fin n → F}

theorem mem_cappedHoms_iff_kills_cusps (W : Subgroup F) (hW : IsClosed (W : Set F)) {n' : ℕ} (y : Fin n' → W)
    (hC : CuspsOf x W y) (φ : ContinuousPadicComplexHoms p W) :
    φ ∈ HCb p x W ↔ ∀ e, (φ : W → ℂ_[p]) (y e) = 0 := by
  constructor
  · intro h e
    obtain ⟨c, t, ht⟩ := hC.1 e
    refine h (y e) ⟨c, t, ?_⟩
    have : (y e : F) ∈ Cyc (y e : F) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
    rw [ht] at this
    exact this.1
  · rintro h d ⟨c, t, hd⟩
    obtain ⟨e, v, hv, he⟩ := hC.2 c t
    have hd' : (d : F) ∈ Cyc (v * y e * v⁻¹) := by
      rw [← he]
      exact ⟨hd, d.2⟩
    let v' : W := ⟨v, hv⟩
    refine isHom_eq_zero_of_mem_cyc p W hW (φ : W → ℂ_[p]) φ.2 (v' * y e * v'⁻¹) d ?_ hd'
    rw [CuspWeights.cpHom_map_conj p φ.2, h e]

end

end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights
