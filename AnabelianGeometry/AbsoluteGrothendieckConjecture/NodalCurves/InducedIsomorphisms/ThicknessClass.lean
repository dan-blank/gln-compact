import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_eq_zero_of_root_pow_eq_one {ε : ℕ → Qb p} (hε : CurveSurfaceGroup.Eps p ε) {a : ℤ_[p]}
    (h : ∀ m : ℕ, (1 : Qb p) = ε m ^ (PadicInt.toZModPow m a).val * 1) : a = 0 := by
  refine PadicInt.ext_of_toZModPow.1 fun m => ?_
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [map_zero, ← ZMod.val_eq_zero]
  exact Nat.eq_zero_of_dvd_of_lt ((hε m).1.dvd_of_pow_eq_one _ (by simpa using (h m).symm)) (ZMod.val_lt _)

theorem valuation_div_self_sub_one_lt_one {M : Type} [Field M] [Algebra (Qb p) M] (V : ValuationSubring M) {s : M} (hs : s ≠ 0) :
    V.valuation (s / s - algebraMap (Qb p) M 1) < 1 := by
  rw [div_self hs, map_one, sub_self, map_zero]
  exact zero_lt_one

variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n}
  {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
