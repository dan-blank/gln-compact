import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GraphFixed

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj Cv FlagAtVertex yAt as_NE as_NE_cyc)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Nod Onto)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape grd conjNormal_map_eq_map_conjNormal fix_ne imageGraph_flagGenerator_eq continuous_ofInjective_vertex)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]

theorem exists_pow_conj_of_marking {n : ℕ} {x : Fin n → π.ker} (h : MkAll p π x) (e : E) (c : Fin n) :
    ∃ f : π.ker, PwA (x c) (chF π e) (f * MulAut.conjNormal e (x c) * f⁻¹) := by
  obtain ⟨f, hf⟩ := h e c
  refine ⟨f, profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_⟩
  have := N.quotient_finite_of_isOpen ho
  let l : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  have h1 := hf N hN ho (ex (chF π e) (l * m)) fun ζ hζ => profiniteCyclotomicChar_spec _ (l * m) ζ (by
    rw [PNat.mul_coe, pow_mul, show ζ ^ (l : ℕ) = 1 from hζ, one_pow])
  have h2 := pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_modEq_of_dvd (chF π e) (m := m) (m' := l * m) (by rw [PNat.mul_coe]; exact dvd_mul_left _ _))
  have h3 := N.mul_mem h1 h2
  rwa [mul_assoc, inv_mul_cancel_left] at h3

omit [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace π.ker] in
theorem am_loc {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [TotallyDisconnectedSpace B] {pr : B →* Γ} [CompactSpace pr.ker] {i : pr.ker →* π.ker} {J : B →* E}
    (hi : Continuous i) (hs : Function.Surjective pr) (h1 : ∀ γ : B, π (J γ) = pr γ) (h2 : ∀ d : pr.ker, J d = i d)
    {n : ℕ} {x : Fin n → pr.ker} (h : MkAll p pr x) (e : E) (c : Fin n) :
    ∃ γ : B, π (J γ) = π e ∧ PwA (i (x c)) (chF π e) (MulAut.conjNormal (J γ) (i (x c))) := by
  obtain ⟨γ, hγ⟩ := hs (π e)
  obtain ⟨f, hf⟩ := exists_pow_conj_of_marking h γ c
  have q : pr f = 1 := f.2
  refine ⟨f * γ, by rw [h1, map_mul, q, one_mul, hγ], ?_⟩
  have h3 := profinitePow_map i hi hf
  rw [conjNormal_map_eq_map_conjNormal h2, show MulAut.conjNormal ((f : B) * γ) (x c) = f * MulAut.conjNormal γ (x c) * f⁻¹ from
    Subtype.ext (by simp [mul_assoc])]
  unfold chF at h3 ⊢
  rwa [hγ] at h3
end

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
