import AnabelianGeometry.TeichmullerForms.Rigidity.SpectralDecomposition
import AnabelianGeometry.TeichmullerForms.Rigidity.Hyperelliptic
import AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Main


namespace MainClauses.AnabelianReciprocity.Forms.Rigidity

theorem spectralDecomposition_of [RiemannExistence]
    (h : ∀ g p P, 2 ≤ g → p.Prime → IsProSurfaceGroup p g P →
      ∀ᶠ k in Filter.atTop, FormsAreNormed g P k ∧ EvaluationsSpan g P k) :
    SpectralDecomposition := fun g p hg hp =>
  have := Fact.mk hp
  ⟨Curve.nonempty g, exists_isProSurfaceGroup p g, fun P hP =>
    (h g p P hg hp hP).mono fun _ hk => decomposition hg hP (MochizukiProPIsomorphism.holds p) hk.1 hk.2⟩

end MainClauses.AnabelianReciprocity.Forms.Rigidity
