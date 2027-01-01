import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CrossingHomomorphism.Obstruction

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SharpEdgeCount
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} {k : ℕ} {c : Fin k → F}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
  {o t : procyclicCosetSpace c → V}

def locallyConstantCombination (fs : Fin k → locallyConstantModP p V) (a : Fin k → ZMod p) : locallyConstantModP p V := ∑ s, a s • fs s

theorem locallyConstantCombination_apply (fs : Fin k → locallyConstantModP p V) (a : Fin k → ZMod p) (w : V) :
    locallyConstantCombination p fs a w = ∑ s, a s * fs s w := by
  unfold locallyConstantCombination
  rw [locallyConstant_zmod_sum_apply]
  rfl

theorem locallyConstantCombination_d (fs : Fin k → locallyConstantModP p V) (hfs : ∀ s e, fs s (t e) - fs s (o e) = edgeOrbitIndicator p c s e)
    (a : Fin k → ZMod p) (e : procyclicCosetSpace c) :
    locallyConstantCombination p fs a (t e) - locallyConstantCombination p fs a (o e) = a e.1 := by
  classical
  rw [locallyConstantCombination_apply, locallyConstantCombination_apply, ← Finset.sum_sub_distrib]
  simp only [← mul_sub, hfs, unit_ind_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem partB_fwd (hT : isProfiniteTreeModP p c V o t) (fs : Fin k → locallyConstantModP p V)
    (hfs : ∀ s e, fs s (t e) - fs s (o e) = edgeOrbitIndicator p c s e) {Ω : Type} (r : Ω → V)
    (o' t' : Fin k → Ω) (ho' : ∀ s, ∃ x : F, x • r (o' s) = o (baseEdge c s))
    (ht' : ∀ s, ∃ x : F, x • r (t' s) = t (baseEdge c s)) (a : Fin k → ZMod p)
    (ha : ∀ z : F, ∑ s, a s * (fs s (z • o (baseEdge c s)) - fs s (o (baseEdge c s))) = 0) :
    ∃ φ : Ω → ZMod p, ∀ s, a s = φ (t' s) - φ (o' s) := by
  have hinv : ∀ (z : F) (w : V), locallyConstantCombination p fs a (z • w) = locallyConstantCombination p fs a w := by
    intro z w
    have e := ha z
    rw [locallyConstantCombination_apply, locallyConstantCombination_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← e]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_sub, crossingHom_indep_vertex p hT s (fs s) (hfs s) z w]
  refine ⟨fun ω => locallyConstantCombination p fs a (r ω), fun s => ?_⟩
  obtain ⟨x, hx⟩ := ho' s
  obtain ⟨x', hx'⟩ := ht' s
  show a s = locallyConstantCombination p fs a (r (t' s)) - locallyConstantCombination p fs a (r (o' s))
  rw [← hinv x' (r (t' s)), ← hinv x (r (o' s)), hx, hx', locallyConstantCombination_d p fs hfs a (baseEdge c s)]
  rfl

end
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CrossingHomomorphism
