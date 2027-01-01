import GaussianModel.MaassForms.RemoteFields.Conjugates.Basic
import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.MaassForms.RichFields.SubfieldConstants
import GaussianModel.MaassForms.RichFields.Subfield
import GaussianModel.Foundations.Nullstellensatz.Hensel.Main
import GaussianModel.Foundations.Nullstellensatz.Imaginaries.SeparablyClosed

noncomputable section

namespace GaussianFoundations.Galois
open Maass Filter Topology

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {I ι : Type} [Finite ι] {k E N : SubField Ω} {X : Ω.Sub ι}

theorem PartialFieldEmb.range_toFEmb (σ : PartialFieldEmb k Ω') : σ.toSitedFieldEmbedding.range = σ.range := SubField.ext fun _ _ _ =>
  ⟨fun ⟨X, _, e⟩ => ⟨_, k.incl_mem X, e⟩, fun ⟨X, x, e⟩ => ⟨k.toLin X, trivial, (congrArg _ (k.incl_toLin x)).trans e⟩⟩

namespace IsClosure
variable (h : IsClosure k k) (r : k.Rich)
include h r

theorem closed_range (σ : PartialFieldEmb k Ω') : IsClosure σ.range σ.range := by
  rw [← σ.range_toFEmb]; exact (Remote.isClosure_lin h r).image σ.toSitedFieldEmbedding

omit h in
theorem of_closed_range (σ : PartialFieldEmb k Ω') (h : IsClosure σ.range σ.range) : IsClosure k k := by
  have e : σ.symm.range = k := le_antisymm (σ.symm.range_le.2 fun _ _ _ => σ.symm_mem) fun _ _ X x => ⟨_, σ.range_self x, σ.symm_apply_apply x⟩
  exact e ▸ h.closed_range (r.range σ) σ.symm

variable (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)]

theorem isClosure_ultrapower : IsClosure (k.upow 𝒰) (k.upow 𝒰) := by
  have i := Remote.isRich_of_isClosure h r
  have := Nullstellensatz.Imaginaries.isClosure_range IsRich.out (Nullstellensatz.theorem89Closed 𝒰 (fun _ => k.lin) (fun _ => i.out) _
    (FieldUltraproduct.ultra 𝒰 _) fun _ => Remote.separablyClosed (Remote.isClosure_lin h r)) (k.incl.upow 𝒰)
  simpa only [SitedFieldEmbedding.upow, SitedFieldEmbedding.range_uprod, k.range_incl] using this

omit r in
theorem galois_le (g : IsGaloisExt E N) (r : E.Rich) (l : E ≤ k) : N ≤ k := le_sup_right.trans (h.le (g.enlarge r l))

omit r in
theorem exists_closure_le (r : E.Rich) (l : E ≤ k) : ∃ N ≤ k, IsClosure E N := by
  obtain ⟨Ω', _, _, j, N, c⟩ := exists_closure r
  have le := (h.image j).galois_le c.1 (r.image j) ((SubField.gc j).monotone_l l)
  have e : (N.preimage j).image j = N := ((SubField.gc j).l_u_le N).antisymm fun _ _ Y y => by obtain ⟨X, -, rfl⟩ := le y; exact ⟨X, y, rfl⟩
  exact ⟨N.preimage j, ((SubField.gc j).monotone_u le).trans (by simp), .of_image j (e.symm ▸ c) r⟩

end IsClosure

namespace IsGaloisExt
variable (g : IsGaloisExt E N) (r : E.Rich)
include g r

theorem mem_closed {M : SubField Ω} {D : SubField Ω'} (σ : PartialFieldEmb M Ω') (h : IsClosure D D) (p : D.HasPackings)
    (l : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Ω.Sub ι⦄, E X → M X ∧ D (σ X)) (m : M X) (n : N X) : D (σ X) := by
  have le : E ≤ M ⊓ N := le_inf (fun _ _ _ x => (l x).1) g.le
  have r' := g.rich_of_intermediate r le inf_le_right
  obtain ⟨G, _, _, _, _, _, ⟨ρ⟩⟩ := g.of_le r le inf_le_right
  obtain ⟨Ω'', _, _, j, τ, e⟩ := ((Theory.out Ω).facts ρ r').extend (σ.restrict inf_le_left)
  have k := (g.hasRoots r τ (F := D.image j) fun _ _ X x => ⟨_, (l x).2, (e (le x)).symm⟩).isGaloisExt (p.image j)
  simpa [e ⟨m, n⟩] using (h.image j).le k (SubField.sup_right (τ.range_self n))

end IsGaloisExt
end GaussianFoundations.Galois
