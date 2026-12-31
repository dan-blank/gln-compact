import GaussianModel.Foundations.Laurent.GaloisGroup.Basic

noncomputable section
namespace GaussianFoundations.Laurent
open Set Function Label AlgClosure
variable {R R' L E : Type} [OpField R] [OpField R'] [OpField L] [OpField E] {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [CGroup H] {Δ : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  {T : Type*} [MeasurableSpace T] [MulAction G T] [MeasurableSMul₂ G T] [StandardBorelSpace T] {Y : Cover R G} {Γ : Subgroup G}
  {φ : R →ₒ L} {ψ : R →ₒ R'}
set_option linter.unusedSectionVars false

namespace Cover

theorem HasHom.exists_splitting {f : AbsGal R →ₜ* H} {π : H →ₜ* G} (h : Y.HasHom (π.comp f)) (s : Surjective f) :
    ∃ (L : Type) (_ : OpField L) (φ : R →ₒ L) (ρ : OpAction H L) (u : _), Y.Monodromy φ ρ u π := by
  obtain ⟨v, h⟩ := h
  obtain ⟨L, _, φ, j, ρ, e, o, q, r⟩ := h.1.exists_quotient f s
  obtain ⟨u, rfl⟩ := exists_preimageOn j (v := v) fun a B => (r _).2 fun d z => by simpa [z] using congr($(h.3 d a) B)
  refine ⟨L, _, φ, ρ, u, o, (solves_image j).1 (by simpa [e] using h.2), s.forall.2 fun d a => Label.ext fun B b => j.injective ?_⟩
  simpa [q, b] using congr($(h.3 d a) B)

theorem HasGroup.exists_splitting (h : Y.HasGroup Γ) : ∃ (L : Type) (_ : OpField L) (φ : R →ₒ L) (ρ : OpAction Γ L) (u : _), Y.Monodromy φ ρ u (subHom Γ) := by
  have := h.isClosed
  obtain ⟨f, k, rfl⟩ := h.exists_hom
  exact k.exists_splitting (f := ⟨(f : AbsGal R →* G).rangeRestrict, f.continuous.subtype_mk _⟩) f.rangeRestrict_surjective

theorem Connected.exists_splitting (h : Y.Connected) : ∃ (L : Type) (_ : OpField L) (φ : R →ₒ L) (ρ : OpAction G L) (u : _), Y.Monodromy φ ρ u (.id G) :=
  let ⟨f, k⟩ := Y.exists_hom; k.exists_splitting (f := f) (k.connected_iff.1 h)

namespace Monodromy
variable {ρ : OpAction Δ L} {u : Frame →[Sym] Label L G} {f : Δ →ₜ* G} (h : Y.Monodromy φ ρ u f)
include h

theorem eq_one {d} (a) (e : ∀ B, ρ d (u a B) = u a B) : f d = 1 :=
  (map_mul_right_inj (k := measurable_mul_const 1)).1 ((h.3 d a).symm.trans (by ext; simp [e]))

theorem faithful (i : Injective f) : ρ.Faithful := fun _ e => i ((h.eq_one default fun _ => e _).trans (map_one f).symm)

theorem exists_embedding_fixed {N : Subgroup G} [N.Normal] (k : (Y.image ψ).Reduces N) {i : R →ₒ E} {j : E →ₒ L} (e : j.comp i = φ)
    (n : ∀ d x, f d ∈ N → ρ d (j x) = j x) (t : ρ.Faithful) : ∃ τ : E →ₒ R', τ.comp i = ψ := by
  obtain ⟨σ, p⟩ := h.1.isGalois.exists_lift ((emb R').comp ψ)
  have z x : σ (φ x) = emb R' (ψ x) := congr($p x)
  obtain ⟨r, q⟩ := h.1.exists_restriction t σ (action R') (by simp [z, (AlgClosure.galois R').fixes])
  have l := ((h.image (AlgClosure.galois R') p q).hasGroup.2 k).le
  refine ((σ.comp j).exists_comp_eq (emb R') fun x => (AlgClosure.galois R').mem_range.2 fun d => by simp [q, n (r d) x (l ⟨d, rfl⟩)]).imp fun τ c => ?_
  exact OpHom.ext fun x => (emb R').injective (by simpa [← z, ← e] using congr($c (i x)))

theorem iso_one_iff (i : Injective f) : Y.image ψ ≋ 1 ↔ ∃ τ : L →ₒ R', τ.comp φ = ψ :=
  ⟨fun k => h.exists_embedding_fixed (j := .id L) (reduces_bot.2 k) rfl (by simp +contextual [map_eq_one_iff f i]) (h.faithful i),
    fun ⟨τ, e⟩ => e ▸ Cover.iso_one_iff.2 ⟨_, h.2.image τ⟩⟩

end Monodromy
end Cover
end GaussianFoundations.Laurent
