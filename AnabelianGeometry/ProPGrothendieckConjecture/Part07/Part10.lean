import AnabelianGeometry.ProPGrothendieckConjecture.Part07
import ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck
namespace FinitelyGeneratedFields
open scoped NumberField Pointwise

theorem mk_lift {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [MulSemiringAction G B]
    [SMulCommClass G A B] [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G] [TopologicalSpace B] [DiscreteTopology B] [ContinuousSMul G B]
    [Algebra.IsInvariant A B G] (Q : Ideal B) [Q.IsPrime] (φ : B ≃+* B)
    (hφ : ∀ a : A, φ (algebraMap A B a) - algebraMap A B a ∈ Q) :
    ∃ h : G, ∀ b, φ (h • b) - b ∈ Q := by
  have hfix : ∀ (h : G) (a : A), h • algebraMap A B a = algebraMap A B a := fun h a => smul_algebraMap h a
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := A) (G := G) Q (Q.comap φ) (by
    ext a
    simp only [Ideal.mem_comap]
    exact ⟨fun h => (Q.sub_mem_iff_left h).1 (hφ a), fun h => (Q.sub_mem_iff_right h).1 (hφ a)⟩)
  let ψ : B ≃+* B := (MulSemiringAction.toRingEquiv G B h).trans φ
  have hψ : ∀ b, ψ b = φ (h • b) := fun _ => rfl
  have hQ : Q = Q.map (ψ : B →+* B) := by
    have : Q.comap ψ = Q := by
      ext b
      rw [Ideal.mem_comap, hψ, ← Ideal.mem_comap, hh, Ideal.smul_mem_pointwise_smul_iff]
    conv_rhs => rw [← this]
    exact (Ideal.map_comap_of_surjective (ψ : B →+* B) ψ.surjective Q).symm
  let σ : (B ⧸ Q) ≃ₐ[A ⧸ Q.under A] B ⧸ Q :=
    { Ideal.quotientEquiv Q Q ψ hQ with
      commutes' := by
        intro a
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        change Ideal.Quotient.mk Q (ψ (algebraMap A B a)) = Ideal.Quotient.mk Q (algebraMap A B a)
        rw [Ideal.Quotient.eq, hψ, hfix]
        exact hφ a }
  obtain ⟨k, hk⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q σ
  refine ⟨h * k.1⁻¹, fun b => ?_⟩
  have e := DFunLike.congr_fun hk (Ideal.Quotient.mk Q (k.1⁻¹ • b))
  change Ideal.Quotient.mk Q (k.1 • k.1⁻¹ • b) = Ideal.Quotient.mk Q (ψ (k.1⁻¹ • b)) at e
  rw [smul_inv_smul, hψ] at e
  rw [mul_smul, ← Ideal.Quotient.eq, ← e]

end FinitelyGeneratedFields
end ProPGrothendieck
