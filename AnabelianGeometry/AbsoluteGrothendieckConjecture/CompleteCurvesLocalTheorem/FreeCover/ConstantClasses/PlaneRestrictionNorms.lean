import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Notation
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.ConstantClasses.PlaneRestrictionLattice

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho
open AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z)

theorem theta_mem_gaussField₃ (i : Fin (M.d + 1 + M.e)) : s.G.θ i ∈ s.G.FF := by
  rw [← SetLike.mem_coe, s.G.FF_eq]
  exact subset_closure (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))

theorem substitutionScalars_mem_gaussField (n : ℕ) (i : Fin s.S.g) : substitutionScalars₂ s n i ∈ s.G.FF := by
  have hv : ∀ l, s.S.vr' l ∈ s.G.FF := fun l => s.hF ▸ s.S.C_le_F' (s.S.K'_le_C (s.S.vr'_mem l))
  refine Fin.cases ?_ (fun l => ?_) i
  · rw [substitutionScalars₂, Fin.cons_zero]
    exact mul_mem (pow_mem (natCast_mem _ _) _) (theta_mem_gaussField₃ s _)
  · rw [substitutionScalars₂, Fin.cons_succ]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (hv l)) (theta_mem_gaussField₃ s _)

theorem norm_substitutionScalars_mul_eq_radius (n : ℕ) : ‖substitutionScalars₂ s n 0‖ * ((p : ℝ) ^ n * ‖s.S.vr‖) = s.S.rad 0 ∧
    ∀ l : Fin s.S.e, ‖substitutionScalars₂ s n l.succ‖ * (p : ℝ) ^ n = s.S.rad l.succ := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  constructor
  · rw [substitutionScalars₂, Fin.cons_zero, norm_mul, norm_pow, s.G.norm_p, firstGaussVariable, norm_gaussVariable_eq_one₂, W4Base.rad, Fin.cons_zero, inv_pow]
    field_simp
  · intro l
    rw [substitutionScalars₂, Fin.cons_succ, norm_mul, norm_mul, norm_pow, s.G.norm_p, upsilonGaussVariable, norm_gaussVariable_eq_one₂, W4Base.rad, Fin.cons_succ, inv_pow]
    field_simp

variable (H : Subgroup s.Γ) (bp : s.IsPlaneBase H)

theorem seriesToPlaneHom_convergent_contractive (n : ℕ) {f : s.S.PS} (hf : f ∈ s.S.PolydiscTateAlgebra ⊤) :
    T2 ((s.pb H bp).r n) ((s.pb H bp).ρ n) (seriesToPlaneHom s n f) ∧ (s.pb H bp).ga n (seriesToPlaneHom s n f) ≤ s.S.gauss f ∧
    (f ∈ s.S.PolydiscTateAlgebra s.G.FF → (s.pb H bp).IsConvergentOverSubfield n (seriesToPlaneHom s n f)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := leafSeriesToPlane_convergent_and_gaussNorm_le (substitutionScalars₂ s n) (mul_pos (pow_pos hp n) (norm_pos_iff.2 s.S.baseElementNeZero))
    (pow_pos hp n) (norm_substitutionScalars_mul_eq_radius s n).1 (norm_substitutionScalars_mul_eq_radius s n).2 hf.1
  refine ⟨h.1, h.2, fun hF => ⟨h.1, leafSeriesToPlane_coeff_mem s.S s.G.FF (substitutionScalars₂ s n) (substitutionScalars_mem_gaussField s n) f hF.2⟩⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.ConstantClassPlane.Rho
end
