import AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.Schemes.InvertibleTensorSection


open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.Polarisation

theorem AlgebraicGeometry.Scheme.Modules.IsInvertible.exists_unit_hom_tensor_ne_zero
    {X : Scheme} [IsIntegral X] (𝓛 𝓜 : X.Modules)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓜 : Scheme.Modules.IsInvertible 𝓜)
    (hs : ∃ s : 𝟙_ X.Modules ⟶ 𝓛, s ≠ 0) (ht : ∃ t : 𝟙_ X.Modules ⟶ 𝓜, t ≠ 0) :
    ∃ u : 𝟙_ X.Modules ⟶ 𝓛 ⊗ 𝓜, u ≠ 0 := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_exists_unit_hom_tensor_ne_zero.solution
