import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivarianceExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.EquivariantEmbeddingUniqueness
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.InertiaGeneratedSubgroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenSubgroupRank

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} {a b : Fin g → (⊤ : Subgroup Q)}

omit [CharZero k] [IsAlgClosed k] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
  [TotallyDisconnectedSpace Q] in
theorem fx_comp_top_eq_range {KK V : Type} [Field KK] [Algebra k KK] [Group V] (af : Q →* RingAut KK) (φ : V →* Q) :
    fx k (af.comp φ) ⊤ = fx k af φ.range := by
  unfold fx
  congr 1
  ext z
  exact ⟨fun h _ ⟨v, e⟩ => e ▸ h v trivial, fun h d _ => h _ ⟨d, rfl⟩⟩

def normalCoreConjHom {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) : D.normalCore →* D :=
  (Subgroup.inclusion D.normalCore_le).comp (MulAut.conjNormal d : MulAut D.normalCore).toMonoidHom

theorem coe_normalCoreConjHom_apply {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) (v : D.normalCore) : (normalCoreConjHom D d v : Q) = d * v * d⁻¹ := rfl

theorem normalCoreConjHom_range {Q : Type} [Group Q] (D : Subgroup Q) (d : Q) : (normalCoreConjHom D d).range = D.normalCore.subgroupOf D := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  refine ⟨?_, fun h => ⟨⟨d⁻¹ * x * d⁻¹⁻¹, D.normalCore_normal.conj_mem _ h _⟩, Subtype.ext ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact D.normalCore_normal.conj_mem _ v.2 d
  · rw [coe_normalCoreConjHom_apply]; simp [mul_assoc]

end ProPGrothendieck
