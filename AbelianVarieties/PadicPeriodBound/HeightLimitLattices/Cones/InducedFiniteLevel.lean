import AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.LatticeDefs

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem PP
namespace Gr
variable {A : Arith} {G σ : Type} [Group G] [Fintype G] [Fintype σ]

def ioS (π : G →* GG Name) (S : A.M.Sub σ) : A.M.Sub (G × σ) :=
  Arith.perm (Equiv.prodComm σ G) (Sub.pi fun g => (A.act.hom (π g)).app σ S)
variable {π : G →* GG Name}
omit [Group G] [Fintype G] [Fintype σ] in
theorem permMatrix_prodComm_eq_selection : bijectionMatrix ℚ (Equiv.prodComm σ G) = sel ℚ (Prod.swap : G × σ → σ × G) := by
  ext ⟨g, s⟩ ⟨s', g'⟩
  by_cases h : s' = s ∧ g' = g
  · simp [bijectionMatrix, sel, h]
  · have h' : ¬ (g' = g ∧ s' = s) := fun a => h a.symm
    simp [bijectionMatrix, sel, h, h']
theorem inducedSub_eq_map (S : A.M.Sub σ) :
    ioS π S = (Sub.pi fun g => (A.act.hom (π g)).app σ S).map (sel ℚ (Prod.swap : G × σ → σ × G)) := by
  rw [← permMatrix_prodComm_eq_selection]; rfl
theorem inducedSub_eq_comap (S : A.M.Sub σ) :
    ioS π S = (Sub.pi fun g => (A.act.hom (π g)).app σ S).comap (sel ℚ (Prod.swap : σ × G → G × σ)) := by
  classical
  rw [inducedSub_eq_map]
  exact Sub.map_eq_comap (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) (by rw [sel_mul_sel_eq_sel_comp]; exact sel_id_eq_one) _
theorem inducedSub_sup (S S' : A.M.Sub σ) : ioS π (S ⊔ S') = ioS π S ⊔ ioS π S' := by
  simp only [inducedSub_eq_map, Hom.app_sup]
  exact (congrArg _ (Sub.pi_sup _ _)).trans (Sub.map_sup _ _ _)
theorem inducedSub_inf (S S' : A.M.Sub σ) : ioS π (S ⊓ S') = ioS π S ⊓ ioS π S' := by
  simp only [inducedSub_eq_comap, Hom.app_inf]
  exact (congrArg _ (Sub.pi_inf _ _)).trans (Sub.comap_inf _ _ _)
theorem length_inducedSub (S : A.M.Sub σ) : lg (ioS π S) = card G * lg S := by
  classical
  have e : lg (Sub.pi fun g => (A.act.hom (π g)).app σ S : A.M.Sub (σ × G)) = card G * lg S := by
    rw [length_pi₂]; simp [A.act_length]
  rw [← e, inducedSub_eq_map]
  refine le_antisymm (length_map_le₆ _ _) ?_
  have := length_map_le₆ (sel ℚ (Prod.swap : σ × G → G × σ))
    ((Sub.pi fun g => (A.act.hom (π g)).app σ S).map (sel ℚ (Prod.swap : G × σ → σ × G)) : A.M.Sub (G × σ))
  rw [Sub.map_map, sel_mul_sel_eq_sel_comp] at this
  have e : sel ℚ ((Prod.swap : G × σ → σ × G) ∘ (Prod.swap : σ × G → G × σ)) = 1 := sel_id_eq_one
  rwa [e, Sub.map_one] at this
theorem word_inducedSub {S : A.M.Sub σ} (h : A.Word S) : A.Word (ioS π S) :=
  Arith.word_map _ (Arith.word_pi fun _ => Arith.word_act _ h)
end Gr
end HeightLimitLattices
