import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism

namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [Group F'] {M M' : Type} [Field M] [Field M']
  {π : GaM M →* F} {π' : GaM M' →* F'} {ψ ψ1 : M ≃+* M'} {Ψ Ψ1 : AlgebraicClosure M ≃+* AlgebraicClosure M'}
  {φ φ1 : F ≃* F'}

theorem exists_induces_trans_of_conj (hs : Function.Surjective π') (h : Ind π π' ψ Ψ φ) (t : F') (ht : ∀ y : F, φ1 y = t * φ y * t⁻¹) :
    ∃ δ : GaM M', π' δ = t ∧ Ind π π' ψ (Ψ.trans δ.toRingEquiv) φ1 := by
  obtain ⟨δ, rfl⟩ := hs t
  have k := induces_trans h (ind_refl_conj π' δ)
  exact ⟨δ, rfl, k.1, fun γ γ' hγ => (k.2 γ γ' hγ).trans (ht _).symm⟩
end

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g n : ℕ} {x : Fin n → F} {M : Type} [Field M]
  [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M} {S : Finset (Place (Qb p) M)}
  {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}

theorem grp_eps_cus_of_isCurveW (h : IsCurveW p ρ1 x g M b S π a ε) : CurveSurfaceGroup.Grp p S π ∧ CurveSurfaceGroup.Eps p ε ∧ CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b x := by
  obtain ⟨-, h2, h3, h4, h5, h6, -, -, h9, h10⟩ := h
  refine ⟨⟨h4, h5, fun γ => (h6 γ).trans ⟨fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O hV hO δ hδ =>
    h4 V O δ hV ⟨hO, hδ⟩, fun h N h1 h2 h3 h4 => h N h1 h2 h3 fun V O δ hV hδ => h4 V O hV hδ.1 δ hδ.2⟩⟩, h9, h2, h3,
    fun c => ?_⟩
  obtain ⟨O, γ, a1, a2, a3, a4⟩ := h10 c
  exact ⟨γ, ⟨O, ⟨a1, a2⟩, a4⟩, a3⟩

theorem cusp_generator_ne_one (h : In p) (hZ : Zen_Cut p) (hQ : CuspSectionOpenSubgroup p) (hp : p ≠ 2) (hX : IsCurveW p ρ1 x g M b S π a ε)
    (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) (h3 : 3 ≤ 2 * g + n) (c : Fin n) : x c ≠ 1 := by
  obtain ⟨G3, H0, ρ3, ρ, α, β, y, s, -, a2, a3, a4, -, -, a7, -⟩ := hQ hp G1 F ρ1 g n x M b S π a ε c hX ho h3
  intro e
  exact (hZ (cuspSectionMarkedGroup h.w.w.ex a3 a4 a7)).1 c (isConj_one_right.1 (e ▸ a2 c))
end

end
end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
