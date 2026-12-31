import AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceForm.ProportionalForms

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section

variable (p : ℕ) [Fact p.Prime]

section Grp
variable {F : Type} [Group F] [TopologicalSpace F]

theorem h2_hom_restrict {V : Subgroup F} {l : F → ℤ_[p]} (hl : IsHom p (⊤ : Subgroup F) l) :
    IsHom p V l :=
  ⟨hl.1.mono (fun x _ => Subgroup.mem_top x),
    fun x _ y _ => hl.2 x (Subgroup.mem_top x) y (Subgroup.mem_top y)⟩

theorem h2_hom_comp {T : MulAut F} (hT : Continuous T) {l : F → ℤ_[p]}
    (hl : IsHom p (⊤ : Subgroup F) l) : IsHom p (⊤ : Subgroup F) (fun x => l (T x)) := by
  refine ⟨?_, fun x _ y _ => by
    simp only [map_mul]; exact hl.2 _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)⟩
  have hc : Continuous l := by simpa using hl.1
  exact (hc.comp hT).continuousOn

def h2_Good {g : ℕ} (A B : Fin g → (⊤ : Subgroup F)) (V : Subgroup F) : Prop :=
  ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∃ y : ℤ_[p], y ≠ 0 ∧
    ∀ l l', IsHom p (⊤ : Subgroup F) l → IsHom p (⊤ : Subgroup F) l' →
      om p a b l l' = y * om p A B l l'

theorem h2_good_all [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hCH : OpenSubgroupIndexPInduction p) (hSS : SurfStep_Cut p) (hP : ProP p F)
    {g : ℕ} {A B : Fin g → (⊤ : Subgroup F)} (hS : SurfSys p ⊤ g A B) :
    ∀ V : Subgroup F, IsOpen (V : Set F) → h2_Good p A B V := by
  refine hCH F hP (h2_Good p A B) ⟨g, A, B, hS, 1, one_ne_zero, fun l l' _ _ => (one_mul _).symm⟩ ?_
  rintro U U' hU ⟨g1, a, b, hS1, y, hy, hom⟩ hI
  obtain ⟨g2, a2, b2, hS2, hom2⟩ := hSS F U U' g1 a b hU hI hS1
  refine ⟨g2, a2, b2, hS2, (p : ℤ_[p]) * y, mul_ne_zero ?_ hy, fun l l' hl hl' => ?_⟩
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · rw [hom2 l l' (h2_hom_restrict p hl) (h2_hom_restrict p hl'), hom l l' hl hl', mul_assoc]

end Grp

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
