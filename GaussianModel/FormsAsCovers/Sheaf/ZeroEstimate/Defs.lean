import GaussianModel.AllRanks.Variety.GenericPoints.Main

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology

variable {K F Ω ι : Type} [OpField K] [OpField F] [OpField Ω] [Consts K F]

variable (K F) in
structure Points where
  I : Type
  W : Ultrafilter I
  [unbounded : GaussianFoundations.Unbounded (W : Filter I)]
  p : ℕ → F →ₒ Power K W
  generic : Grand.Variety.IsGeneric (Power.diag W) p
  val : ℕ → I → F → K
  points (v) : IsPoints W (val v)
  rep (v t) : Rep (val v · t) (p v t)
  q : ℕ ⊕ ℕ → F →ₒ Power K (W.bind fun ω => W.map (ω, ·))
  generic_q : Grand.Variety.IsGeneric (Power.diag _) q
  rep_inl (v t) : Rep (fun ω : I × I => val v ω.1 t) (q (.inl v) t)
  rep_inr (v t) : Rep (fun ω : I × I => val v ω.2 t) (q (.inr v) t)

attribute [instance] Points.unbounded

namespace Points
variable (P : Points K F)

def span (T : Set F) : AddSubgroup ((P.I → F) × (ℕ → Power K P.W)) :=
  .closure {x | ∃ t ∈ T, ∃ b a, Rep b a ∧ x = (fun ω => t * emb K F (b ω), fun v => P.p v t * a)}

theorem mem_span {T : Set F} {t b a} (m : t ∈ T) (h : Rep b a) : (fun ω => t * emb K F (b ω), fun v => P.p v t * a) ∈ P.span T :=
  AddSubgroup.subset_closure ⟨t, m, b, a, h, rfl⟩

@[gcongr] theorem span_mono {T T' : Set F} (h : T ⊆ T') : P.span T ≤ P.span T' :=
  AddSubgroup.closure_mono fun _ ⟨t, m, e⟩ => ⟨t, h m, e⟩

end Points
end FormsAsCovers.Sheaf.Zero
