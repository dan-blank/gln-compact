import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

theorem edgeOrbitIndicator_smul (s : Fin k) (z : F) (e : procyclicCosetSpace c) : edgeOrbitIndicator p c s (z • e) = edgeOrbitIndicator p c s e := rfl

theorem smul_sub_eq_smul_sub_of_invariant_coboundary (hT : isProfiniteTreeModP p c V o t) (f : locallyConstantModP p V)
    (hinv : ∀ (z : F) e, f (t (z • e)) - f (o (z • e)) = f (t e) - f (o e)) (z : F) (v v' : V) :
    f (z • v) - f v = f (z • v') - f v' := by
  obtain ⟨-, -, heo, het, -, hconst, -⟩ := hT
  let fz : locallyConstantModP p V := ⟨fun w => f (z • w) - f w,
    (f.isLocallyConstant.comp_continuous (continuous_const_smul z)).sub f.isLocallyConstant⟩
  obtain ⟨C, hC⟩ := hconst fz (fun e => by
    show f (z • t e) - f (t e) = f (z • o e) - f (o e)
    rw [← heo, ← het]
    linear_combination hinv z e)
  exact (hC v).trans (hC v').symm

theorem crossingHom_indep_vertex (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (f : locallyConstantModP p V)
    (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (z : F) (v v' : V) :
    f (z • v) - f v = f (z • v') - f v' :=
  smul_sub_eq_smul_sub_of_invariant_coboundary p hT f (fun z e => by rw [hf, hf, edgeOrbitIndicator_smul]) z v v'

theorem crossingHom_mem_H0 (hT : isProfiniteTreeModP p c V o t) (s : Fin k) (f : locallyConstantModP p V)
    (hf : ∀ e, f (t e) - f (o e) = edgeOrbitIndicator p c s e) (v : V) :
    (fun z => f (z • v) - f v) ∈ homsVanishingOnStabilizers p F V := by
  have hind := crossingHom_indep_vertex p hT s f hf
  refine ⟨⟨?_, fun x y => ?_⟩, fun w y hy => ?_⟩
  · have hc : Continuous (fun z : F => f (z • v) - f v) :=
      (f.continuous.comp (continuous_id.smul continuous_const)).sub continuous_const
    exact (IsLocallyConstant.iff_continuous _).2 hc
  · show f ((x * y) • v) - f v = (f (x • v) - f v) + (f (y • v) - f v)
    have e1 := hind x (y • v) v
    rw [mul_smul]
    linear_combination e1
  · show f (y • v) - f v = 0
    rw [hind y v w, hy, sub_self]

theorem intersectionFormModP_antisymm (l m : F → ZMod p) : intersectionFormModP p a b l m = - intersectionFormModP p a b m l := by
  unfold intersectionFormModP
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem hom_conj_eq_of_smul_rep_eq {Ω : Type} (r : Ω → V) (i : Fin k) (ω : Ω) (h : F → ZMod p)
    (hh : isLocallyConstantHomZMod p (MulAction.stabilizer F (r ω)) h) (w : V) (hw : ∀ y ∈ Cyc (c i), y • w = w)
    (x x2 : F) (hx : x • r ω = w) (hx2 : x2 • r ω = w) :
    h (x⁻¹ * c i * x) = h (x2⁻¹ * c i * x2) := by
  have hci : c i ∈ Cyc (c i) := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  refine hom_conj_eq_of_mem_coset p _ h hh.2 x x2 (c i) ?_ ?_
  · rw [MulAction.mem_stabilizer_iff, mul_smul, hx2, ← hx, inv_smul_smul]
  · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hx, hw _ hci, ← hx, inv_smul_smul]

end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
