import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.BoundaryPoints.CocycleAlgebra.Values
import ArtinConjecture.SolubleLayers.BoundaryPoints.Tori
import ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import ArtinConjecture.SolubleLayers.BoundaryPoints.Jet
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p} {Y : Data D} {L L' : D.TotallyRealLayer} {J B B' W : Finset (Marked p)} {q : Marked p}

namespace Fields.TotallyRealLayer
variable (L)
theorem isConj : IsConj L.K D.g₀ := by
  have f : D.g₀ ∈ L.F.toSubgroup := D.Ω_le _ L.reach D.g₀_mem
  have c := LayerAuxiliary.isConj D
  exact ⟨fun x => and_congr (c.conj x) (Place.Aux.conj_iff f x), fun h => c.not_mem h.1, ⟨c.sq, L.F.mul_mem f f⟩, c.eps⟩
variable {L}
theorem Abelian.finite (h : L.Abelian L') : (L.chars L').Finite := LayerAuxiliary.finite h
@[simp] theorem ram_one : L.ram 1 = ∅ := by simp [ram]
theorem IsReal.ram {η} (h : L.IsReal η) : IsPrimeSet L.K (L.ram η) ∧ ∀ w ∈ L.ram η, w.IsFixed := by
  obtain ⟨M, hM⟩ := LayerAuxiliary.exists_field _ h.isOpen
  obtain ⟨S, s1, s2⟩ := M.exists_level
  exact ⟨⟨fun γ k w ⟨g, a, b⟩ => ⟨⟨γ, k⟩ * g * ⟨γ, k⟩⁻¹, Place.conj_mem_I_smul.2 a, by simpa using b⟩,
    s1.finite.subset (Set.image_mono fun w ⟨g, a, b⟩ => by_contra fun n => b ((hM g).1 (s2 w n a)))⟩,
    fun w ⟨g, a, b⟩ => by_contra fun n => b (h.triv g (D.Ω_fixed _ (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia n a)))⟩
end Fields.TotallyRealLayer

structure Data.Above (Y : Data D) (L L' : D.TotallyRealLayer) (B B' : Finset (Marked p)) : Prop where
  isTestPrimeSet₂ : Y.Probes L' B'
  eq : ∀ T, lev L'.K T B' = lev L.K T B
  card : B'.card = L'.K.toSubgroup.relIndex L.K * B.card

theorem Data.Probes.mono (h : Y.Probes L B) (k : J ⊆ B) : Y.Probes L J := ⟨fun q a => h.1 q (k a), h.2.mono k⟩
instance LayerAuxiliary.N_normal : (Y.N.subgroupOf L.K).Normal := ⟨fun _ n g => LayerAuxiliary.N_conj g.2.1 n⟩

namespace Torus
variable (𝒯 : Torus Y L) {R : Type} [CommRing R] [Algebra ℤ_[p] R]

theorem anti_l (i) : L.isConj.Anti (𝒯.l i) := fun x => (𝒯.coord i).anti x _ rfl

theorem testPrime_mem_lines (h : Y.IsTestPrime q) : q ∈ 𝒯.Lines := by
  have s := LayerAuxiliary.isStd_of_isProbe L h
  obtain ⟨y, r, f, e⟩ := h.frob
  have m := LayerAuxiliary.regular_mem L r
  refine ⟨s, fun k => (LayerAuxiliary.isConj D).not_mem ?_,
    fun i => (𝒯.anti_l i).sq (𝒯.coord i).hom m (by rwa [inK_of_mem s.isFrob.1]), ?_⟩
  · simpa using D.K.mul_mem (D.K.inv_mem m.1) (𝒯.modulus.split _ k ⟨Place.Aux.frob_mem f, D.Ω_galois.le (LayerAuxiliary.regular_Ω r)⟩)
  · obtain ⟨γ, k, x, n, rfl⟩ := r
    exact ⟨γ, k, _, mul_mem n (LayerAuxiliary.N_θ n), by simp [e, mul_assoc]⟩
theorem new (h : Y.Probes L J) : New L.K 𝒯.S J := ⟨fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).1, fun q a => (𝒯.testPrime_mem_lines (h.1 q a)).2.1, h.2⟩
variable {𝒯} {χ η : L.G →* Rˣ} {f : Y.𝕋 →+* R}

end Torus
end ArtinSoluble.D
